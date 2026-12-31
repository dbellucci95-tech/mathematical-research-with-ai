import MonoVIBasePower
import MonoVIBasePaired

/-! A complete resolution for special powers with a detectable root. -/
namespace Mono.Power
set_option autoImplicit false
universe u
variable {A : Type u} {x y w p q : List A} {k : Nat} {a b : A}

/-- A test on a single copy of the root, with the right context shifted. -/
def Detect (w x y : List A) :=
  ∀ g : Vert A → Int, Respect (BasisRel x y) g →
    ∃ f : Edge A → Int, Respect (BasisRel x y) f ∧
      ∀ l t, (path l w t).eval f = g (l,PUnit.unit,w++t)

def modules (A : Type u) : Nat → Type u
| 0 => PUnit
| 1 => A
| _+2 => PUnit

def signIndex : Nat → Bool
| 0 => true
| n+1 => !(signIndex n)

theorem finite (h : Listed A) : ∀ n, Listed (modules A n)
| 0 | _+2 => ⟨[PUnit.unit], by intro i; cases i; simp⟩
| 1 => h

theorem inv_right (s : Side w k x y) (t : List A) : Rel x y (pw w k++(w++t)) t := by
  rw [← List.append_assoc,pw_snoc]
  exact rel_product s.cut (.same t)

theorem read_path (s : Side w k x y) {f : Edge A → Int}
    {g : Vert A → Int} (hg : Respect (BasisRel x y) g)
    (det : ∀ l t, (path l w t).eval f = g (l,PUnit.unit,w++t))
    (l t r : List A) (n : Nat) (e : Rel x y (pw w n++t) r) :
    (path l (pw w n) t).eval f =
      (Cycle.trail (rot w k) n (l,PUnit.unit,r)).eval g := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    have u : Rel x y (w++(pw w n++t)) r := by simpa only [pw,List.append_assoc] using e
    have d : Rel x y (pw w n++t) (pw w k++r) :=
      (inv_right s _).flip.chain (rel_product (.same _) u)
    rw [pw,path_split,det,hg (l,PUnit.unit,w++(pw w n++t)) (l,PUnit.unit,r)
      ⟨.same _,rfl,u⟩,ih _ _ d]
    rfl

theorem norm_path (s : Side w k x y) {f : Edge A → Int}
    {g : Vert A → Int} (hg : Respect (BasisRel x y) g)
    (det : ∀ l t, (path l w t).eval f = g (l,PUnit.unit,w++t))
    (i : Vert A) : (path i.1 (pw w (k+1)) i.2.2).eval f =
      (Cycle.trail (rot w k) (k+1) i).eval g := by
  rcases i with ⟨l,⟨⟩,r⟩
  exact read_path s hg det l r r _ (rel_product s.cut (.same r))

theorem face_rot (s : Side w k x y) (nw : w ≠ []) {f : Edge A → Int}
    (hf : Respect (BasisRel x y) f) (i : Vert A) :
    (face x y (rot w k i)).eval f = (face x y i).eval f := by
  let g (j : Vert A) := (path j.1 w (pw w k++j.2.2)).eval f
  have hg : Respect (BasisRel x y) g := by
    intro a b h
    exact path_invariant f hf h.1 (rel_product (.same _) h.2.2) _
  have det (l t : List A) : (path l w t).eval f = g (l,PUnit.unit,w++t) :=
    path_invariant f hf (.same l) (inv_right s t).flip _
  have eq := (norm_path s hg det (rot w k i)).trans
    ((Cycle.norm_rotate (cycle s nw) hg i).trans (norm_path s hg det i).symm)
  unfold face
  rw [eval_sub,eval_sub]
  rcases s with ⟨e,d⟩|⟨d,e⟩ <;> simp only [e,d,path,Lin.eval,eq]

/-- The extra implication needed to attach the periodic complex at degree two. -/
def Kernel (w : List A) (k : Nat) (x y : List A) :=
  ∀ z : Lin (Vert A), EqLin (BasisRel x y) (z.bind (face x y)) .zero →
    EqLin (BasisRel x y) (z.bind (Cycle.trail (rot w k) (k+1))) .zero

theorem detector_kernel (s : Side w k x y) (r : Detect w x y) : Kernel w k x y := by
  intro z h
  intro g hg
  obtain ⟨f,hf,det⟩ := r g hg
  have H := h _ hf
  rw [eval_bind,Lin.eval] at H
  rw [eval_bind,Lin.eval]
  have eq := norm_path s hg det
  rcases s with ⟨e,d⟩|⟨e,d⟩
  · have E (i : Vert A) : (face x y i).eval f =
        (Cycle.trail (rot w k) (k+1) i).eval g := by
      unfold face
      rw [eval_sub,e,d,eq,path,Lin.eval,Int.sub_zero]
    rw [funext E] at H
    exact H
  · have E (i : Vert A) : (face x y i).eval f =
        0 - (Cycle.trail (rot w k) (k+1) i).eval g := by
      unfold face
      rw [eval_sub,e,d,eq,path,Lin.eval]
    rw [funext E,eval_diff (fun _ => 0) (fun i => (Cycle.trail (rot w k) (k+1) i).eval g),
      eval_zero _ _ (fun _ => rfl)] at H
    omega

theorem face_exact (s : Side w k x y) (nw : w ≠ []) (r : Kernel w k x y) (z : Lin (Vert A)) :
    EqLin (BasisRel x y) (z.bind (face x y)) .zero ↔
      ∃ b : Lin (Vert A), EqLin (BasisRel x y) (b.bind (Cycle.minus (rot w k))) z := by
  constructor
  · intro h
    exact (Cycle.norm_exact (cycle s nw) z).mp (r z h)
  · rintro ⟨b,hb⟩ f hf
    rw [eval_bind,Lin.eval,← hb _ (fun i j r => (face_map x y).1 i j r f hf),eval_bind]
    refine eval_zero _ b ?_
    intro i
    rw [Cycle.minus_eval,face_rot s nw hf,Int.sub_self]

def periodic (w : List A) (k : Nat) (m : Bool) :=
  if m then Cycle.minus (rot w k) else Cycle.trail (rot w k) (k+1)

theorem periodic_exact (s : Side w k x y) (nw : w ≠ []) (m : Bool) (z : Lin (Vert A)) :
    EqLin (BasisRel x y) (z.bind (periodic w k m)) .zero ↔
      ∃ b : Lin (Vert A), EqLin (BasisRel x y) (b.bind (periodic w k (!m))) z := by
  cases m with
  | false => exact Cycle.norm_exact (cycle s nw) z
  | true => exact Cycle.minus_exact (cycle s nw) z

theorem periodic_map (s : Side w k x y) (nw : w ≠ []) (m : Bool) :
    BiMap x y (periodic w k m) := by
  cases m with
  | false => exact Cycle.trail_map (cycle s nw) _
  | true => exact Cycle.minus_map (cycle s nw)

def boundary (w : List A) (k : Nat) (x y : List A) :
    ∀ n : Nat, Basis A (modules A (n+1)) → Lin (Basis A (modules A n))
| 0 => delta
| 1 => face x y
| n+2 => periodic w k (signIndex n)

theorem kernel_resolution (ha : Listed A) (s : Side w k x y) (nw : w ≠ [])
    (r : Kernel w k x y) : FreeInfinity x y := by
  refine ⟨modules A,finite ha,aug,boundary w k x y,aug_map x y,?_,aug_surjective x y,
    vertex_exact x y,?_⟩
  · intro n
    match n with
    | 0 => exact delta_map x y
    | 1 => exact face_map x y
    | n+2 => exact periodic_map s nw (signIndex n)
  · intro n c
    match n with
    | 0 => exact edge_exact x y c
    | 1 => exact face_exact s nw r c
    | n+2 => exact periodic_exact s nw (signIndex n) c

theorem resolution (ha : Listed A) (s : Side w k x y) (nw : w ≠ [])
    (r : Detect w x y) : FreeInfinity x y :=
  kernel_resolution ha s nw (detector_kernel s r)

theorem marked (s : Side (p++a::q) k x y) (hp : a ∉ p) (hq : a ∉ q) :
    Detect (p++a::q) x y := by
  intro g hg
  let v := pw (p++a::q) k
  let G (i : Vert A) := g (i.1++(a::q)++v,PUnit.unit,p++[a]++i.2.2)
  have H : Respect (BasisRel x y) G := by
    intro i j h
    exact hg _ _ ⟨rel_product (rel_product h.1 (.same _)) (.same _),rfl,rel_product (.same _) h.2.2⟩
  refine ⟨letterTest a G,letter_respects a G H,?_⟩
  intro l t
  rw [path_split,path_missing hp,path,Lin.eval,path_missing hq,Lin.eval]
  simp only [letterTest,if_pos rfl,Int.add_zero,Int.zero_add]
  simp only [ite_true,G]
  exact hg _ _ ⟨by simpa [v,pw] using rel_product (.same l) s.cut,rfl,by simp; exact .same _⟩

theorem paired [DecidableEq A] (s : Side (p++[a]) k x y) (ne : a ≠ b)
    (h : Paired.Blocks a b p) (init : p = a::q) : Detect (p++[a]) x y := by
  intro g hg
  let w := p++[a]
  let G (i : Vert A) := g (i.1,PUnit.unit,w++i.2.2)
  have H : Respect (BasisRel x y) G := by
    intro i j hh
    exact hg _ _ ⟨hh.1,rfl,rel_product (.same _) hh.2.2⟩
  let u := q++[a]++pw w k
  let v := [a]++pw w k
  have i : Rel x y (a::u) [] := by simpa [u,w,init,pw] using s.cut
  have j : Rel x y (p++v) [] := by simpa [v,w,pw] using s.cut
  refine ⟨Paired.test a b u v G,Paired.test_respects H a b u v,?_⟩
  intro l t
  rw [path_split,Paired.blocks_zero H ne i v h]
  simp only [path,Lin.eval,Paired.test,if_pos rfl,List.nil_append,Int.zero_add,Int.add_zero]
  exact hg _ _ ⟨by simpa using rel_product (.same l) j,rfl,.same _⟩

theorem marked_power (ha : Listed A) (s : Side (p++a::q) k x y)
    (hp : a ∉ p) (hq : a ∉ q) : FreeInfinity x y :=
  resolution ha s (by simp) (marked s hp hq)

theorem paired_power (ha : Listed A) (s : Side (p++[a]) k x y) (ne : a ≠ b)
    (h : Paired.Blocks a b p) (init : p = a::q) : FreeInfinity x y := by
  classical
  exact resolution ha s (by simp) (paired s ne h init)

theorem all_orders (ha : Listed A) (a : A) (n : Nat) :
    FreeInfinity (pw [a] (n+1)) [] ∧ FreeInfinity [] (pw [a] (n+1)) :=
  ⟨marked_power (p:=[]) (a:=a) (q:=[]) (k:=n) ha (.inl ⟨rfl,rfl⟩) (by simp) (by simp),
   marked_power (p:=[]) (a:=a) (q:=[]) (k:=n) ha (.inr ⟨rfl,rfl⟩) (by simp) (by simp)⟩

theorem all_ababa (ha : Listed A) (ne : a ≠ b) (n : Nat) :
    FreeInfinity (pw [a,b,a,b,a] (n+1)) [] ∧ FreeInfinity [] (pw [a,b,a,b,a] (n+1)) := by
  have h : Paired.Blocks a b [a,b,a,b] := .pair (.pair .nil)
  exact ⟨paired_power (k:=n) ha (.inl ⟨rfl,rfl⟩) ne h rfl,
    paired_power (k:=n) ha (.inr ⟨rfl,rfl⟩) ne h rfl⟩
theorem aa (ha : Listed A) (a : A) : FreeInfinity [a,a] [] ∧ FreeInfinity [] [a,a] :=
  all_orders ha a 1

theorem square_ababa (ha : Listed A) (ne : a ≠ b) :
    FreeInfinity [a,b,a,b,a,a,b,a,b,a] [] ∧ FreeInfinity [] [a,b,a,b,a,a,b,a,b,a] :=
  all_ababa ha ne 1
end Mono.Power
