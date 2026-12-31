import MonoVIBaseInitial
/-!
The longest common prefix and longest common suffix cannot have a
nonempty common join when the relation has no common seal. Reverse both
words if necessary so that the shorter of the two margins is first.
-/
namespace Mono.Signed
universe u
variable {A : Type u} {a b : A} {x y u v p r : List A}

def Long (p x y : List A) :=
  p <+: x ∧ p <+: y ∧ ∀ z, z <+: x → z <+: y → z.length ≤ p.length

theorem longest (x y : List A) : ∃ p, Long p x y := by
  induction x generalizing y with
  | nil =>
    exact ⟨[],⟨[],rfl⟩,⟨y,rfl⟩,fun _ e _ => e.length_le⟩
  | cons a x ih =>
    cases y with
    | nil => exact ⟨[],⟨_,rfl⟩,⟨[],rfl⟩,fun _ _ f => f.length_le⟩
    | cons b y =>
      by_cases h : a = b
      · subst b
        obtain ⟨p,⟨s,e⟩,⟨t,f⟩,max⟩ := ih y
        refine ⟨a::p,⟨s,by simp [e]⟩,⟨t,by simp [f]⟩,?_⟩
        rintro (_|⟨i,z⟩) ⟨s,u⟩ ⟨t,v⟩
        · exact Nat.zero_le _
        exact Nat.succ_le_succ (max z ⟨s,(List.cons.inj u).2⟩ ⟨t,(List.cons.inj v).2⟩)
      · refine ⟨[],⟨_,rfl⟩,⟨_,rfl⟩,?_⟩
        rintro (_|⟨i,z⟩) ⟨s,u⟩ ⟨t,v⟩
        · exact Nat.zero_le _
        exact False.elim (h ((List.cons.inj u).1.symm.trans (List.cons.inj v).1))

theorem common_reverse (h : Common p x y) : Common p.reverse x.reverse y.reverse := by
  have n : p.reverse ≠ [] := by simpa using h.1.1
  exact ⟨⟨n,h.1.2.2.reverse,h.1.2.1.reverse⟩,⟨n,h.2.2.2.reverse,h.2.2.1.reverse⟩⟩

theorem rel_reverse (h : Rel x y u v) : Rel x.reverse y.reverse u.reverse v.reverse := by
  induction h with
  | same => exact .same _
  | step l t =>
    simpa only [List.reverse_append,List.append_assoc] using
      (Rel.step (x:=x.reverse) (y:=y.reverse) t.reverse l.reverse)
  | flip _ q => exact .flip q
  | chain _ _ q k => exact .chain q k

theorem reverse_potential (h : NoOverlap.Integrates x.reverse y.reverse) :
    NoOverlap.Integrates x y := by
  intro g hg
  let f (z : Vert A) := g (z.2.2.reverse,PUnit.unit,z.1.reverse)
  have good : Respect (BasisRel x.reverse y.reverse) f := by
    intro i j k
    exact hg _ _ ⟨by simpa using rel_reverse k.2.2,rfl,by simpa using rel_reverse k.1⟩
  obtain ⟨pot,law⟩ := h f good
  refine ⟨fun w => pot w.reverse,fun l t => ?_⟩
  simpa [f,List.append_assoc] using law t.reverse l.reverse

theorem shorter_prefix (nx : x ≠ []) (ny : y ≠ []) (nc : ¬∃ s, Common s x y)
    (lp : Long p x y) (rx : r <:+ x) (ry : r <:+ y) (le : p.length ≤ r.length) :
    NoOverlap.Integrates x y := by
  have clear (w : List A) (rw : r <:+ w) : Clear p w := by
    intro s h k
    by_cases z : s = []
    · exact z
    have q : s <:+ r := by
      rcases List.suffix_or_suffix_of_suffix h rw with u|u
      · exact u
      rw [u.eq_of_length_le (Nat.le_trans k.length_le le)]
      exact ⟨[],rfl⟩
    exact False.elim (nc ⟨s,⟨z,k.trans lp.1,q.trans rx⟩,⟨z,k.trans lp.2.1,q.trans ry⟩⟩)
  have hx := clear x rx
  have hy := clear y ry
  obtain ⟨⟨s,rfl⟩,⟨t,rfl⟩,max⟩ := lp
  cases s with
  | nil =>
    simp only [List.append_nil] at hx nx
    exact False.elim (nx (hx p ⟨[],rfl⟩ ⟨[],by simp⟩))
  | cons a s =>
    cases t with
    | nil =>
      simp only [List.append_nil] at hy ny
      exact False.elim (ny (hy p ⟨[],rfl⟩ ⟨[],by simp⟩))
    | cons b t =>
      apply anchored_integrates hx hy
      intro eq
      subst b
      have h := max (p++[a]) ⟨s,by simp⟩ ⟨t,by simp⟩
      simp only [List.length_append,List.length_cons,List.length_nil] at h
      omega

theorem incompressible_potential (nx : x ≠ []) (ny : y ≠ [])
    (nc : ¬∃ s, Common s x y) : NoOverlap.Integrates x y := by
  obtain ⟨p,lp⟩ := longest x y
  obtain ⟨q,lq⟩ := longest x.reverse y.reverse
  rcases Nat.le_total p.length q.length with l|l
  · exact shorter_prefix (r:=q.reverse) nx ny nc lp
      (by simpa using lq.1.reverse) (by simpa using lq.2.1.reverse) (by simpa)
  · apply reverse_potential
    refine shorter_prefix (r:=p.reverse) (by simpa using nx) (by simpa using ny) ?_ lq
      lp.1.reverse lp.2.1.reverse (by simpa)
    rintro ⟨s,h⟩
    exact nc ⟨s.reverse,by simpa using common_reverse h⟩

theorem incompressible_resolution (ha : Listed A) (nx : x ≠ []) (ny : y ≠ [])
    (nc : ¬∃ s, Common s x y) : FreeInfinity x y :=
  resolution_two ha (NoOverlap.injective (incompressible_potential nx ny nc))

end Mono.Signed
