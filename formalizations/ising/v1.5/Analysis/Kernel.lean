import KernelSpec
namespace Conormal
variable {T A I : Type} [Ring T] [AddCommGroup A] {D : Data T I} {f : T → T → A}
theorem sum_right (B : Balanced D f) {x : T} (hx : D.w x) (g : I → T)
    (hg : ∀ i, D.w (g i)) (U : Finset I) :
    D.w (∑ i ∈ U, g i) ∧ f x (∑ i ∈ U, g i) = ∑ i ∈ U, f x (g i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [D.zero, B.z x hx]
  | @insert i U hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, B.add _ _ _ hx (hg i) ih.1, ih.2]
    exact ⟨D.add (hg i) ih.1,rfl⟩

theorem coordinates (B : Balanced D f) (l : List (T × T)) (h : Pairs D l) :
    D.w (mult l) ∧ (∀ i, D.w (D.d i (mult l))) ∧
    ∃ S : Finset I, ∀ U : Finset I, S ⊆ U →
      (∑ i ∈ U, f (D.d i (mult l)) (D.e i)) = observe f l := by
  classical
  induction l with
  | nil =>
    simp [mult,observe,D.zero,D.dz,B.z',D.mem]
  | cons v l ih =>
    obtain ⟨hx,hy⟩ := h v List.mem_cons_self
    obtain ⟨ht,hd,S,hs⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    obtain ⟨V,hV⟩ := D.basis _ hy
    have e : mult (v::l) = v.1*v.2 + mult l := by simp [mult]
    rw [e]
    refine ⟨D.add (D.left _ hy) ht, ?_, S ∪ V, ?_⟩
    · intro i
      rw [D.da _ (D.left _ hy) ht, D.dl i _ hy]
      exact D.add (D.right hx _) (hd i)
    intro U hu
    obtain ⟨hu₁,hu₂⟩ := Finset.union_subset_iff.mp hu
    have ex (i : I) : f (D.d i (v.1*v.2+mult l)) (D.e i) =
        f v.1 (D.d i v.2 * D.e i) + f (D.d i (mult l)) (D.e i) := by
      rw [D.da _ (D.left _ hy) ht,D.dl i _ hy,B.add' _ _ _ (D.right hx _) (hd i) (D.mem i),
          B.bal _ _ _ hx (D.mem i)]
    simp only [ex,Finset.sum_add_distrib,hs U hu₁]
    rw [← (sum_right B hx (fun i => D.d i v.2 * D.e i) (fun i => D.left _ (D.mem i)) U).2,
        hV U hu₂]
    simp [observe]

theorem kernel : Kernel := by
  classical
  intro T A I _ _ D f B l m hl hm eq
  have hm' : Pairs D (m.map split) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact ⟨D.right (hm w hw).1 _,(hm w hw).2.2⟩
  obtain ⟨S,hs⟩ := (coordinates B l hl).2.2
  obtain ⟨U,hu⟩ := (coordinates B _ hm').2.2
  rw [← hs (S ∪ U) Finset.subset_union_left, eq, hu _ Finset.subset_union_right]
  clear hl eq hs hu hm'
  induction m with
  | nil => simp [observe]
  | cons v m ih =>
    have hv := hm v List.mem_cons_self
    change f (v.1*v.2.1) v.2.2 + observe f (m.map split) = 0
    rw [B.kill _ _ _ hv.1 hv.2.1 hv.2.2, zero_add]
    exact ih fun w hw => hm w (List.mem_cons_of_mem _ hw)
end Conormal
