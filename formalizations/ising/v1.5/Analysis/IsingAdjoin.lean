import LayerFinal
noncomputable section
namespace Kinetic.Layer
open Ising
open scoped Classical
variable {n : ℕ}

def observeMatrix (n : ℕ) : Square n := Matrix.diagonal (fun x => (sensor x : ℝ))

theorem literal_adjoin (L : List (X n)) (hl : StateList L) (T U M : Square n) :
    M ∈ Algebra.adjoin ℝ ({observeMatrix n,T,U} : Set (Square n)) ↔
      MagnetizationAlgebra realOps laws.toCoordinates L sensor T U M := by
  let G : Set (Square n) := {observeMatrix n,T,U}
  constructor
  · intro hm A c o t u s
    let B := asAlgebra L hl A c o
    have sub : Algebra.adjoin ℝ G ≤ B := by
      apply Algebra.adjoin_le
      intro N h
      simp only [G,Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl|rfl
      · rw [diagonal_eq_matrix] at s
        exact s
      · exact t
      · exact u
    exact sub hm
  · intro h
    let B := Algebra.adjoin ℝ G
    have c : Closed realOps L (fun R => Matrix.of R ∈ B) := by
      refine ⟨B.zero_mem,fun _ _ x y => B.add_mem x y,fun a _ x => B.smul_mem x a,?_⟩
      intro F H x y
      rw [product_eq_matrix L hl]
      exact B.mul_mem x y
    apply h (fun R => Matrix.of R ∈ B) c
    · rw [one_eq_matrix]
      exact B.one_mem
    · exact Algebra.subset_adjoin (show T ∈ G by simp [G])
    · exact Algebra.subset_adjoin (show U ∈ G by simp [G])
    · rw [diagonal_eq_matrix]
      exact Algebra.subset_adjoin (show observeMatrix n ∈ G by simp [G])

theorem algebra_identity [NeZero n] (hn : 6 ≤ n) (r : Rates) (ε τ : ℝ)
    (he : -1 < ε) (ne : ε ≠ 0) (ht : 0 < τ) :
    Algebra.adjoin ℝ ({Matrix.diagonal (fun x : X n => (sensor x : ℝ)),
      NormedSpace.exp ℝ (τ • Matrix.of (Q r (fun _ => 1))),
      NormedSpace.exp ℝ (τ • Matrix.of (Q r (clock 0 ε)))} : Set (Square n))
      = (blockMap n).range := by
  let L : List (X n) := Finset.univ.toList
  have hl : StateList L := ⟨Finset.nodup_toList _,fun x => by simp [L]⟩
  apply SetLike.ext
  intro M
  exact (literal_adjoin L hl (Matrix.of (sample r (fun _ => 1) τ))
    (Matrix.of (sample r (clock 0 ε) τ)) M).trans (main_blocks hn r ε τ he ne ht L hl M)
end Kinetic.Layer
