import SamplePositive
noncomputable section
namespace Kinetic.Uniform.Grid
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem block_pos (e : Bool) (m : Fin 7) : 0 < (block e m).length := by
  have cases7 : ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
  cases e <;> rcases cases7 m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [size0,size1,size2,size3,size4,size5,size6,size7,size8,size9,size10,size11,size12,size13] <;> decide

def repeatLevels (e : Bool) : (Fin 7 → ℝ) →ₗ[ℝ] (Col e → ℝ) where
  toFun f := fun c => f c.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lower (b k : ℝ) (nk : k ≠ 0) (e : Bool) : 7 ≤ endpointRank b k nk e := by
  let T := (endpoint b k nk e).mulVecLin
  have inj : Function.Injective (T.rangeRestrict.comp (repeatLevels e)) := by
    intro u v eq
    have H : T (repeatLevels e u) = T (repeatLevels e v) := congrArg Subtype.val eq
    funext m
    let i : Slot e m := ⟨0,block_pos e m⟩
    let rows : Choice e m := fun _ => ([.A],m)
    have ok : ∀ j, (rows j).1 ∈ menu e := by
      intro j
      apply (menu_iff _ _).mpr
      simp [rows,List.count_cons]
    let B := selected b k nk rows
    have P : 0 < ∑ j, B i j := by
      exact Finset.sum_pos (fun j _ => same_level_pos b k nk .A m (point_spec e m j).2)
        ⟨i,Finset.mem_univ _⟩
    have E : B.mulVec (fun _ => u m) i = B.mulVec (fun _ => v m) i :=
      (restrict_row rows ok (repeatLevels e u) i).symm.trans
        ((congrFun H _).trans (restrict_row rows ok (repeatLevels e v) i))
    simp only [Matrix.mulVec,dotProduct,←Finset.sum_mul] at E
    exact mul_left_cancel₀ P.ne' E
  have e7 := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,Fintype.card_fin] at e7
  exact e7

end Kinetic.Uniform.Grid
