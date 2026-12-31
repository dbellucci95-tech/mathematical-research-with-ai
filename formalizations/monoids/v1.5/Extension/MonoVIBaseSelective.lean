import MonoVIBaseOrdered

/-! A one-letter criterion. An ordered set with a monotone action
suffices. A group is useful for constructing such an action, but is
not required in the algebraic proof. -/
namespace Mono.Power
set_option autoImplicit false
universe u v
variable {A : Type u} {H : Type v} [LinearOrder H]
variable {w p q x y : List A} {a : A} {k : Nat}
variable {F : H → List A → H}

structure Selective (w : List A) (a : A) (F : H → List A → H) : Prop where
  right : ∀ {g h : H}, g < h → ∀ t : List A, F g t < F h t
  nil : ∀ g, F g [] = g
  mul : ∀ g l t, F g (l++t) = F (F g l) t
  root : ∀ g, F g w = g
  exists_mark : ∃ p q, w = p++a::q
  separate : ∀ g p q r t, w = p++a::q → w = r++a::t → F g p = F g r → p = r

variable (d : Selective w a F)
include d

theorem Selective.pow (g : H) (n : Nat) : F g (pw w n) = g := by
  induction n with
  | zero => exact d.nil _
  | succ n ih => rw [pw,d.mul,d.root,ih]

theorem Selective.respect (s : Side w k x y) (g : H) {l r : List A}
    (h : Rel x y l r) : F g l = F g r := by
  induction h with
  | same => rfl
  | flip _ ih => exact ih.symm
  | chain _ _ ih ih' => exact ih.trans ih'
  | step l t =>
    rcases s with ⟨i,j⟩|⟨i,j⟩ <;> simp only [i,j,d.mul,d.pow,d.nil]

theorem Selective.peak (g : H) :
    ∃ p q, w = p++a::q ∧ ∀ r b, w = r++a::b → r ≠ p → F g r < F g p := by
  classical
  let I := (Finset.range w.length).filter (fun n => ∃ t, w = w.take n ++ a::t)
  have mem (r t : List A) (h : w = r++a::t) : r.length ∈ I := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,t,?_⟩
    · rw [h,List.length_append,List.length_cons]
      omega
    · rw [h]
      simp
  obtain ⟨r,t,e⟩ := d.exists_mark
  obtain ⟨n,hn,m⟩ := Finset.exists_max_image I (fun i => F g (w.take i)) ⟨_,mem r t e⟩
  obtain ⟨b,eq⟩ := (Finset.mem_filter.mp hn).2
  refine ⟨_,_,eq,?_⟩
  intro u v h off
  have E : w.take u.length = u := by rw [h];simp
  have le := m u.length (mem u v h)
  rw [E] at le
  exact lt_of_le_of_ne le (fun j => off (d.separate g _ _ _ _ h eq j))

omit d in
theorem read_one (s : Side (p++a::q) k x y) (D : Selective (p++a::q) a F)
    (o B : H) (top : ∀ r b, p++a::q = r++a::b → r ≠ p → F B r < F B p)
    {g : Vert A → Int} (hg : Respect (BasisRel x y) g)
    (zero : ∀ i : Vert A, F o i.1 < B → g i = 0)
    (i : Vert A) (le : F o i.1 ≤ B) :
    (path i.1 (p++a::q) (pw (p++a::q) k++i.2.2)).eval
      (letterTest a (extract p a q k g)) = g i := by
  rcases i with ⟨l,⟨⟩,t⟩
  let v := pw (p++a::q) k
  let f := letterTest a (extract p a q k g)
  change F o l ≤ B at le
  have low (r : List A) (j : A) (b : List A) (off : r ≠ p)
      (u : List A) (h : p++a::q = r++j::b) : f (l++r,j,u) = 0 := by
    by_cases hj : j = a
    · subst j
      have z := top r b h off
      have low : F (F o l) r < F B p := by
        rcases lt_or_eq_of_le le with h|h
        · exact lt_trans (D.right h _) z
        · rwa [h]
      have Q := D.right low (a::q)
      rw [← D.mul B,D.root] at Q
      simp only [f,letterTest,if_pos rfl,ite_true,extract]
      apply zero
      simp only [D.mul,D.pow]
      exact Q
    · simp [f,letterTest,hj]
  have left : (path l p ((a::q)++(v++t))).eval f = 0 := by
    apply path_zero
    intro r j b h
    exact low r j (b++a::q) (by
      have d := congrArg List.length h
      simp only [List.length_append,List.length_cons] at d
      intro c
      rw [c] at d
      omega) _ (by simp [h])
  have right : (path ((l++p)++[a]) q (v++t)).eval f = 0 := by
    apply path_zero
    intro r j b h
    simpa only [List.append_assoc] using low (p++[a]++r) j b (by
      intro c
      have d := congrArg List.length c
      simp only [List.length_append,List.length_cons,List.length_nil] at d
      omega) (b++(v++t)) (by simp [h])
  change (path l (p++a::q) (v++t)).eval f = _
  rw [path_split,left,path,Lin.eval,right,Lin.eval,Int.zero_add,Int.add_zero]
  simp only [f,letterTest,if_pos rfl,ite_true,extract]
  refine hg _ _ ⟨by simpa [pw] using rel_product (.same l) s.cut,rfl,?_⟩
  simpa [v,pw] using rel_product s.cut (.same t)

theorem Selective.kernel (s : Side w k x y) (o : H) : Kernel w k x y := by
  intro c hc g hg
  let π := F o
  let z := c.bind (Cycle.trail (rot w k) (k+1))
  let On (S : Finset H) := ∀ f : Vert A → Int, Respect (BasisRel x y) f →
      (∀ i, π i.1 ∈ S → f i = 0) → z.eval f = 0
  have peel (S : Finset H) (hS : On S) (B : H)
      (le : ∀ u ∈ S, u ≤ B) : On (S.erase B) := by
    intro f hf low
    let G (i : Vert A) := if π i.1 = B then f i else 0
    have good : Respect (BasisRel x y) G := by
      intro i j h
      unfold G π
      rw [d.respect s o h.1,hf i j h]
    obtain ⟨p,q,eq,top⟩ := d.peak B
    let test := letterTest a (extract p a q k G)
    have Hf := letter_respects a _ (extract_respects good p a q k)
    let T (i : Vert A) := (path i.1 w (pw w k++i.2.2)).eval test
    have hz : z.eval T = 0 := root_annihilates s hc test Hf
    have th : Respect (BasisRel x y) T := by
      intro i j h
      exact path_invariant test Hf h.1 (rel_product (.same _) h.2.2) _
    have diff : Respect (BasisRel x y) (fun i => T i - f i) :=
      fun i j h => by dsimp only; rw [th i j h,hf i j h]
    have K := hS _ diff (by
      intro i hi
      have lowG (j : Vert A) (h : π j.1 < B) : G j = 0 := if_neg (ne_of_lt h)
      have read : T i = G i := by
        unfold T
        rw [eq]
        exact read_one (eq ▸ s) (eq ▸ d) o B (eq ▸ top) good lowG i (le _ hi)
      change T i - f i = 0
      rw [read,sub_eq_zero]
      unfold G
      split
      · rfl
      · rename_i h
        exact (low i (Finset.mem_erase.mpr ⟨h,hi⟩)).symm)
    rw [eval_diff T f,hz] at K
    omega
  have vanish (S : Finset H) (hs : On S) : z.eval g = 0 := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases h : S.Nonempty
      · obtain ⟨B,hB,m⟩ := Finset.exists_max_image S (fun u => u) h
        exact ih (S.erase B) (Finset.erase_ssubset hB) (peel S hs B m)
      · exact hs g hg (fun i e => False.elim (h ⟨_,e⟩))
  obtain ⟨S,h⟩ := finite_levels π z
  exact vanish S (fun f _ => h f)

theorem Selective.resolution (s : Side w k x y) (o : H) (ha : Listed A) :
    FreeInfinity x y := by
  have nw : w ≠ [] := by obtain ⟨p,q,h⟩ := d.exists_mark; simp [h]
  exact kernel_resolution ha s nw (d.kernel s o)

/- A right-ordered group image need only distinguish prefixes
immediately before a single chosen letter. -/
omit d in
theorem selected_group [Group H] (π : List A → H)
    (right : ∀ {g h : H}, g < h → ∀ t : H, g*t < h*t)
    (mul : ∀ l t, π (l++t) = π l * π t) (root : π w = 1)
    (ex : ∃ p q, w = p++a::q)
    (sep : ∀ p q r t, w = p++a::q → w = r++a::t → π p = π r → p = r) :
    Selective w a (fun g l => g * π l) where
  right h t := right h _
  nil g := by
    have e := mul [] []
    rw [List.nil_append] at e
    have z : π [] = 1 := mul_left_cancel (show π [] * π [] = π [] * 1 from
      by rw [mul_one]; exact e.symm)
    rw [z,mul_one]
  mul g l t := by rw [mul,mul_assoc]
  root g := by rw [root,mul_one]
  exists_mark := ex
  separate _ p q r t i j h := sep p q r t i j (mul_left_cancel h)

end Mono.Power
