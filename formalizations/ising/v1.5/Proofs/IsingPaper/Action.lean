import IsingPaper.Algebra
import IsingPaper.Histories
namespace Ising
set_option autoImplicit false
noncomputable section
open Classical
variable {n : Nat} {K : Type} {L : List (X n)} {s : Scalars K} {M N Q : Mat n K}

theorem sumAdd (t : Laws s) (L : List (X n)) (f g : Vec n K) :
    sum s L (fun i => s.add (f i) (g i)) = s.add (sum s L f) (sum s L g) := by
  induction L with
  | nil => exact (s.az _).symm
  | cons i l ih =>
    change s.add (s.add (f i) (g i)) (sum s l _) =
      s.add (s.add (f i) (sum s l f)) (s.add (g i) (sum s l g))
    rw [ih,←t.assoc, ←t.assoc, t.assoc (g i),s.comm (g i) (sum s l f), t.assoc (sum s l f)]

theorem sumScalar (t : Laws s) (L : List (X n)) (a : K) (f : Vec n K) :
    sum s L (fun i => s.mul a (f i)) = s.mul a (sum s L f) := by
  induction L with
  | nil => exact (s.mz _).symm
  | cons i l ih =>
    change s.add (s.mul a (f i)) (sum s l _) = s.mul a (s.add (f i) (sum s l f))
    rw [ih,t.dist]

theorem sumSwitch (t : Laws s) (L R : List (X n)) (f : Mat n K) :
    sum s L (fun i => sum s R (f i)) = sum s R (fun j => sum s L (fun i => f i j)) := by
  induction L with
  | nil =>
    symm; exact sum_zero _ (fun i _ => rfl)
  | cons i l ih =>
    change s.add (sum s R (f i)) (sum s l _) =
      sum s R (fun j => s.add (f i j) (sum s l (fun k => f k j)))
    rw [ih, sumAdd t R (f i) (fun j => sum s l (fun k => f k j))]

theorem actAdd (t : Laws s) (M : Mat n K) (f g : Vec n K) :
    act s L M (fun i => s.add (f i) (g i)) =
    fun i => s.add (act s L M f i) (act s L M g i) := by
  funext i
  simp only [act,t.dist]
  exact sumAdd t L (fun j => s.mul (M i j) (f j)) (fun j => s.mul (M i j) (g j))

theorem actScalar (t : Laws s) (M : Mat n K) (a : K) (f : Vec n K) :
    act s L M (fun i => s.mul a (f i)) = fun i => s.mul a (act s L M f i) := by
  funext i
  simp only [act,t.mAssoc,t.mComm _ a]
  simpa only [t.mAssoc] using sumScalar t L a (fun j => s.mul (M i j) (f j))

theorem actProd (t : Laws s) (M N : Mat n K) (f : Vec n K) :
    act s L (product s L M N) f = act s L M (act s L N f) := by
  funext i
  simp only [act,product,t.mComm (sum s L _) (f _),←sumScalar t]
  rw [sumSwitch t L L (fun j k => s.mul (f j) (s.mul (M i k) (N k j)))]
  simp only [t.mComm (f _) (s.mul _ _), t.mAssoc]

theorem actDiag (s : Scalars K) (l : StateList L) (g f : Vec n K) :
    act s L (diagonal s g) f = fun i => s.mul (g i) (f i) := by
  funext i
  unfold act
  rw [sum_one _ l.1 (l.2 i) (fun j _ ne => by simp [diagonal,Ne.symm ne,s.zm])]
  simp [diagonal]

theorem actSymmetric (t : Coordinates s) (l : StateList L) (m : Equivariance M) :
    Preserves s L M Symmetric := by
  intro f h i
  symm
  exact sumReindex t L L l.1 l.1 (fun k => ⟨fun _ => l.2 _,fun _ => l.2 _⟩)
    _ _ (fun k => by simp [m i k,h k])

theorem presClosed (t : Laws s) (B : Vec n K → Prop) (b : linearSpace s B) :
    Closed s L (fun M => Preserves s L M B) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro f _
    refine Eq.mpr (congrArg B ?_) b.1
    funext i
    exact sum_zero _ (fun j _ => s.zm _)
  · intro M N m q f h
    refine Eq.mpr (congrArg B ?_) (b.2.1 _ _ (m f h) (q f h))
    funext i
    simp only [t.mdist]
    exact sumAdd t L (fun j => s.mul (M i j) (f j)) (fun j => s.mul (N i j) (f j))
  · intro a M m f h
    refine Eq.mpr (congrArg B ?_) (b.2.2 a _ (m f h))
    funext i
    simp only [←t.mAssoc]
    exact sumScalar t L a (fun j => s.mul (M i j) (f j))
  intro M N m q f h
  change B (act s L (product s L M N) f)
  rw [actProd t]
  exact m _ (q f h)

end
end Ising
