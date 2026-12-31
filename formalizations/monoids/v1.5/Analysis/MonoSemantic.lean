import MonoComparison
noncomputable section
namespace Integral
open Mono Function
universe u
variable {A B C T U M N : Type u} [AddCommGroup M] [AddCommGroup N]
variable {x y : List A}

theorem basic_respect (a b : Mono.Basis A B) (h : BasisRel x y a b) :
    basic x y a = basic x y b := by
  simp only [basic,outer,pair,h.2.1,(word_eq x y).mpr h.1,(word_eq x y).mpr h.2.2]

theorem represent_aug (e : Free x y B →ₗ[E x y] R x y) :
    ∃ a : Mono.Basis A B → Lin (List A), AugMap x y a ∧
      ∀ z, e (val (basic x y) z) = val (basisWord x y) (z.bind a) := by
  choose a ha using fun i => word_surj x y (e (basic x y i))
  refine ⟨a,⟨?_,?_⟩,bind_map _ _ _ _ (fun i => (ha i).symm)⟩
  · intro i j h
    rw [word_iff,ha,ha,basic_respect _ _ h]
  · intro s t i
    rw [word_iff,ha,act_word,ha,← action_basic,map_smul]

theorem represent_bi (d : Free x y B →ₗ[E x y] Free x y C) :
    ∃ a : Mono.Basis A B → Lin (Mono.Basis A C), BiMap x y a ∧
      ∀ z, d (val (basic x y) z) = val (basic x y) (z.bind a) := by
  choose a ha using fun i => basic_surj x y (d (basic x y i))
  refine ⟨a,⟨?_,?_⟩,bind_map _ _ _ _ (fun i => (ha i).symm)⟩
  · intro i j h
    rw [basic_iff,ha,ha,basic_respect _ _ h]
  · intro s t i
    rw [basic_iff,ha,act_free,ha,← action_basic,map_smul]

theorem coord_exact {Z : Type u} [AddCommGroup Z] [Module (E x y) Z]
    (e : Free x y B →ₗ[E x y] Z) (d : Free x y C →ₗ[E x y] Free x y B)
    (a : Mono.Basis A C → Lin (Mono.Basis A B)) (ha : ∀ z,
      d (val (basic x y) z) = val (basic x y) (z.bind a))
    (ex : ∀ x, e x = 0 ↔ ∃ z, d z = x) (u : Lin (Mono.Basis A B)) :
    e (val (basic x y) u) = 0 ↔ ∃ v : Lin (Mono.Basis A C), EqLin (BasisRel x y) (v.bind a) u := by
  rw [ex]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨v,rfl⟩ := basic_surj x y z
    exact ⟨v,(basic_iff _ _ _ _).mpr ((ha v).symm.trans hz)⟩
  · rintro ⟨v,hv⟩
    exact ⟨_,(ha v).trans ((basic_iff _ _ _ _).mp hv)⟩

theorem free_of_ordinary (h : Ordinary x y) : FreeInfinity x y := by
  obtain ⟨P,add,modR,fin,free,e,d,surj,h0,hn⟩ := FPH.all_iff_resolution.mp h
  let B (i : ℕ) := Module.Free.ChooseBasisIndex (E x y) (P i)
  let r (i : ℕ) : Free x y (B i) ≃ₗ[E x y] P i :=
    (Module.Free.chooseBasis (E x y) (P i)).repr.symm
  let E' := e.comp (r 0).toLinearMap
  let D (i : ℕ) := (r i).symm.toLinearMap.comp ((d i).comp (r (i+1)).toLinearMap)
  obtain ⟨a,ha,ea⟩ := represent_aug E'
  choose b hb db using fun i => represent_bi (D i)
  have im (i : ℕ) (u : Free x y (B i)) :
      (∃ w, d i w = r i u) ↔ ∃ w, D i w = u := by
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨(r (i+1)).symm w,by simp [D,hw]⟩
    · rintro ⟨w,rfl⟩
      exact ⟨r (i+1) w,by simp [D]⟩
  refine ⟨B,fun i => listed_finite,a,b,ha,hb,?_,?_,?_⟩
  · intro v
    obtain ⟨z,hz⟩ := surj (val (basisWord x y) v)
    obtain ⟨u,hu⟩ := basic_surj x y ((r 0).symm z)
    refine ⟨u,(word_iff x y _ _).mpr ?_⟩
    rw [← ea,hu]
    simpa [E'] using hz
  · intro z
    rw [word_iff,← ea]
    exact coord_exact E' (D 0) _ (db 0) (fun u => (h0 _).trans (im 0 u)) z
  · intro i z
    rw [basic_iff,← db]
    refine coord_exact (D i) (D (i+1)) _ (db _) (fun u => ?_) z
    rw [← im,← hn]
    simp [D]
theorem semantic : Semantic.{u} := fun _ _ => ⟨ordinary_of_free,free_of_ordinary⟩
theorem main_equivalence : Mono.Goal.{u} ↔ Main.{u} :=
  ⟨fun h _ l x y => ordinary_of_free (h l x y),fun h _ l x y => free_of_ordinary (h l x y)⟩
end Integral
