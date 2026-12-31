import MonoVIBaseCyclic
/-!
A weight criterion on occurrences of one letter. A test supported in
the top remaining weight reads off that part of a finite chain.
The argument uses no cancellation law for the monoid and never divides
the coefficients by the order of the associated cyclic action.
-/
namespace Mono.Power
set_option autoImplicit false
universe u
variable {A : Type u} {a : A} {x y w p q : List A} {k : Nat}
variable {φ : A → Int}

def wt (φ : A → Int) : List A → Int
| [] => 0
| i::t => φ i + wt φ t

theorem wt_append (φ : A → Int) (l t : List A) : wt φ (l++t) = wt φ l + wt φ t := by
  induction l with
  | nil => simp [wt]
  | cons i l ih => simp [wt,ih,Int.add_assoc]

theorem wt_pw (e : wt φ w = 0) (k : Nat) : wt φ (pw w k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pw,wt_append,e,ih]; rfl

theorem wt_rel (s : Side w k x y) (e : wt φ w = 0) {l r : List A}
    (h : Rel x y l r) : wt φ l = wt φ r := by
  induction h with
  | same => rfl
  | flip _ ih => exact ih.symm
  | chain _ _ ih ih' => exact ih.trans ih'
  | step l t =>
    rcases s with ⟨i,j⟩|⟨i,j⟩ <;> simp only [i,j,wt_append,wt_pw e,wt]

def Top (φ : A → Int) (p : List A) (a : A) (q : List A) :=
  wt φ (p++a::q) = 0 ∧
  ∀ r t, p++a::q = r++a::t → r = p ∨ wt φ r < wt φ p

def Extreme (w : List A) :=
  ∃ (φ : A → Int) (p : List A) (a : A) (q : List A), w = p++a::q ∧ Top φ p a q

theorem path_zero (f : Edge A → Int) (l w t : List A)
    (h : ∀ u i v, w = u++i::v → f (l++u,i,v++t) = 0) : (path l w t).eval f = 0 := by
  induction w generalizing l with
  | nil => rfl
  | cons i w ih =>
    have e : f (l,i,w++t) = 0 := by simpa using h [] i w rfl
    rw [path,Lin.eval,Lin.eval,e,Int.zero_add]
    apply ih
    intro u j v hu
    simpa using h (i::u) j v (by simp [hu])

def extract (p : List A) (a : A) (q : List A) (k : Nat)
    (g : Vert A → Int) (i : Vert A) : Int :=
  g (i.1++a::q++pw (p++a::q) k,PUnit.unit,p++[a]++i.2.2)

theorem extract_respects {g : Vert A → Int} (hg : Respect (BasisRel x y) g)
    (p : List A) (a : A) (q : List A) (k : Nat) :
    Respect (BasisRel x y) (extract p a q k g) := by
  intro i j h
  exact hg _ _ ⟨rel_product (rel_product h.1 (.same _)) (.same _),rfl,rel_product (.same _) h.2.2⟩

theorem read_top (s : Side (p++a::q) k x y) (e : Top φ p a q)
    {g : Vert A → Int} (hg : Respect (BasisRel x y) g)
    (B : Int) (zero : ∀ i : Vert A, wt φ i.1 < B → g i = 0)
    (i : Vert A) (le : wt φ i.1 ≤ B) :
    (path i.1 (p++a::q) (pw (p++a::q) k++i.2.2)).eval
      (letterTest a (extract p a q k g)) = g i := by
  rcases i with ⟨l,⟨⟩,t⟩
  let v := pw (p++a::q) k
  let f := letterTest a (extract p a q k g)
  change wt φ l ≤ B at le
  have K : wt φ p + wt φ (a::q) = 0 := by rw [← wt_append,e.1]
  have low (r : List A) (j : A) (b : List A) (off : r ≠ p)
      (u : List A) (h : p++a::q = r++j::b) : f (l++r,j,u) = 0 := by
    by_cases hj : j = a
    · subst j
      have z := (e.2 r b h).resolve_left off
      simp only [f,letterTest,if_pos rfl,ite_true,extract]
      apply zero
      simp only [wt_append,wt_pw e.1]
      omega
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

/-- Enough to know a split upper and lower bound for the finitely many
formal generators of z. -/
theorem bounds (φ : A → Int) (z : Lin (Vert A)) :
    ∃ B : Nat, ∀ f : Vert A → Int,
      (∀ i, -(B : Int) ≤ wt φ i.1 → wt φ i.1 ≤ B → f i = 0) → z.eval f = 0 := by
  induction z with
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | gen i =>
    refine ⟨(wt φ i.1).natAbs,?_⟩
    intro f h
    exact h i (by omega) (by omega)
  | neg u ih =>
    obtain ⟨B,h⟩ := ih
    exact ⟨B,fun f k => by rw [Lin.eval,h f k,Int.neg_zero]⟩
  | add u v ih jh =>
    obtain ⟨B,h⟩ := ih
    obtain ⟨C,j⟩ := jh
    refine ⟨B+C,?_⟩
    intro f t
    rw [Lin.eval,h f (fun i a b => t i (by omega) (by omega)),
        j f (fun i a b => t i (by omega) (by omega))]
    rfl

theorem root_annihilates (s : Side w k x y) {c : Lin (Vert A)}
    (hc : EqLin (BasisRel x y) (c.bind (face x y)) .zero)
    (f : Edge A → Int) (hf : Respect (BasisRel x y) f) :
    (c.bind (Cycle.trail (rot w k) (k+1))).eval
      (fun i => (path i.1 w (pw w k++i.2.2)).eval f) = 0 := by
  let g (j : Vert A) := (path j.1 w (pw w k++j.2.2)).eval f
  have hg : Respect (BasisRel x y) g := by
    intro a b h
    exact path_invariant f hf h.1 (rel_product (.same _) h.2.2) _
  have det (l t : List A) : (path l w t).eval f = g (l,PUnit.unit,w++t) :=
    path_invariant f hf (.same l) (inv_right s t).flip _
  have H := hc f hf
  rw [eval_bind,Lin.eval] at H
  rw [eval_bind,← funext (norm_path s hg det)]
  rcases s with ⟨e,d⟩|⟨d,e⟩
  · have E (i : Vert A) : (face x y i).eval f = (path i.1 (pw w (k+1)) i.2.2).eval f := by
      unfold face
      rw [eval_sub,e,d,path,Lin.eval,Int.sub_zero]
    rw [funext E] at H
    exact H
  · have E (i : Vert A) : (face x y i).eval f = 0 - (path i.1 (pw w (k+1)) i.2.2).eval f := by
      unfold face
      rw [eval_sub,e,d,path,Lin.eval]
    rw [funext E,eval_diff (fun _ => 0) (fun i : Vert A => (path i.1 (pw w (k+1)) i.2.2).eval f),
      eval_zero _ _ (fun _ => rfl)] at H
    omega

theorem extreme_kernel (s : Side w k x y) (u : Extreme w) : Kernel w k x y := by
  obtain ⟨φ,p,a,q,rfl,e⟩ := u
  intro c hc g hg
  let w := p++a::q
  let z := c.bind (Cycle.trail (rot w k) (k+1))
  obtain ⟨B,bd⟩ := bounds φ z
  have desp (n : Nat) : ∀ f : Vert A → Int, Respect (BasisRel x y) f →
      (∀ i, wt φ i.1 ≤ (B : Int) - n → f i = 0) → z.eval f = 0 := by
    induction n with
    | zero =>
      intro f _ h
      exact bd _ (fun i _ le => h i (by omega))
    | succ n ih =>
      intro f hf h
      let F := letterTest a (extract p a q k f)
      have good := letter_respects a _ (extract_respects hf p a q k)
      let H (i : Vert A) := (path i.1 w (pw w k++i.2.2)).eval F
      have hz : z.eval H = 0 := root_annihilates s hc F good
      have gh : Respect (BasisRel x y) H := by
        intro i j e
        exact path_invariant F good e.1 (rel_product (.same _) e.2.2) _
      have d : Respect (BasisRel x y) (fun i => H i - f i) :=
        fun i j r => by dsimp only; rw [gh i j r,hf i j r]
      have b := ih _ d (by
        intro i le
        have j : H i = f i := read_top s e hf ((B : Int)-n) (fun i l => h i (by omega)) i le
        exact Int.sub_eq_zero.mpr j)
      rw [eval_diff H f,hz] at b
      omega
  let G (i : Vert A) := if -(B : Int) ≤ wt φ i.1 then g i else 0
  have H : Respect (BasisRel x y) G := by
    intro i j h
    unfold G
    rw [wt_rel s e.1 h.1,hg i j h]
  have zG := desp (B+B+1) _ H (by
    intro i a
    unfold G
    exact if_neg (by omega))
  have z0 := bd (fun i => G i - g i) (by
    intro i x _
    simp [G,x])
  rw [eval_diff G g,zG] at z0
  change z.eval g = 0
  omega

theorem extreme_power (ha : Listed A) (s : Side w k x y) (u : Extreme w) : FreeInfinity x y := by
  have nw : w ≠ [] := by obtain ⟨_,_,_,_,rfl,_⟩ := u; simp
  exact kernel_resolution ha s nw (extreme_kernel s u)
end Mono.Power
