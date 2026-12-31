import SampleChecker
namespace Kinetic.Uniform.Grid
open Sample
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
def rows0 : List Test := [([.A],0)]
theorem set0 : rows0.Nodup ∧ (∀ t ∈ rows0, t.1 ∈ menu false) := by decide +kernel
theorem size0 : (block false 0).length = 1 := by decide +kernel
def rows1 : List Test := [([.A],1),([.B,.B],0),([.B],1),([.A,.B,.B,.B],3)]
theorem set1 : rows1.Nodup ∧ (∀ t ∈ rows1, t.1 ∈ menu false) := by decide +kernel
theorem size1 : (block false 1).length = 4 := by decide +kernel
def rows2 : List Test := [([.A],2),([.B],1),([.B],3),([.B],2),([.B,.B,.B],3),([.A,.B,.B],2),([.B,.B,.B,.B],0),([.A,.A,.A,.A],3),([.B,.B,.B],4)]
theorem set2 : rows2.Nodup ∧ (∀ t ∈ rows2, t.1 ∈ menu false) := by decide +kernel
theorem size2 : (block false 2).length = 9 := by decide +kernel
def rows3 : List Test := [([.A],3),([.B],4),([.B],2),([.B],3),([.B,.B],5),([.B,.B,.B],3),([.B,.B],1),([.B,.A,.A],4),([.A,.A,.B,.B],2),([.A,.A,.A,.A],3),([.B,.A,.A],3),([.B,.B,.B,.B],4)]
theorem set3 : rows3.Nodup ∧ (∀ t ∈ rows3, t.1 ∈ menu false) := by decide +kernel
theorem size3 : (block false 3).length = 12 := by decide +kernel
def rows4 : List Test := [([.A],4),([.B],5),([.B],3),([.B],4),([.A,.B,.B],4),([.B,.B,.B,.B],3),([.A,.A,.A,.A],3),([.B,.A,.A,.A],4),([.B,.B,.B,.B],2)]
theorem set4 : rows4.Nodup ∧ (∀ t ∈ rows4, t.1 ∈ menu false) := by decide +kernel
theorem size4 : (block false 4).length = 9 := by decide +kernel
def rows5 : List Test := [([.A],5),([.B,.B],6),([.B],5),([.B,.B,.B,.B],3)]
theorem set5 : rows5.Nodup ∧ (∀ t ∈ rows5, t.1 ∈ menu false) := by decide +kernel
theorem size5 : (block false 5).length = 4 := by decide +kernel
def rows6 : List Test := [([.A],6)]
theorem set6 : rows6.Nodup ∧ (∀ t ∈ rows6, t.1 ∈ menu false) := by decide +kernel
theorem size6 : (block false 6).length = 1 := by decide +kernel
def rows7 : List Test := [([.A],0)]
theorem set7 : rows7.Nodup ∧ (∀ t ∈ rows7, t.1 ∈ menu true) := by decide +kernel
theorem size7 : (block true 0).length = 1 := by decide +kernel
def rows8 : List Test := [([.A],1),([.B,.B],0),([.C],0),([.B],1),([.C],1),([.A,.B,.B,.B],3)]
theorem set8 : rows8.Nodup ∧ (∀ t ∈ rows8, t.1 ∈ menu true) := by decide +kernel
theorem size8 : (block true 1).length = 6 := by decide +kernel
def rows9 : List Test := [([.A],2),([.C],1),([.B],1),([.B],3),([.C],3),([.C,.B],2),([.C],2),([.B,.C,.B],0),([.C,.B],3),([.B,.C],3),([.B,.C],2),([.B,.B,.B],3),([.B,.C,.B],4),([.A,.A,.A,.C],3),([.B],2)]
theorem set9 : rows9.Nodup ∧ (∀ t ∈ rows9, t.1 ∈ menu true) := by decide +kernel
theorem size9 : (block true 2).length = 15 := by decide +kernel
def rows10 : List Test := [([.A],3),([.B],4),([.C],4),([.B],2),([.C],2),([.B,.C],4),([.C,.B],3),([.C,.B],4),([.C,.B],1),([.B,.C],2),([.B,.B],1),([.C,.B],2),([.B,.B,.C,.B],6),([.B,.C],3),([.A,.A,.A,.A],3),([.B,.C,.B],3),([.A,.A,.B,.B],3),([.A,.A,.C],5),([.A,.A,.B,.B],2),([.B,.B,.B],4)]
theorem set10 : rows10.Nodup ∧ (∀ t ∈ rows10, t.1 ∈ menu true) := by decide +kernel
theorem size10 : (block true 3).length = 20 := by decide +kernel
def rows11 : List Test := [([.A],4),([.B],5),([.C],5),([.B],3),([.C],3),([.B,.C,.B],5),([.C,.B],4),([.C],4),([.B,.C],3),([.C,.B],3),([.B,.C],4),([.A,.A,.B,.B],3),([.A,.A,.A,.C],3),([.A,.A,.B,.B],4),([.B,.B,.B,.B],4)]
theorem set11 : rows11.Nodup ∧ (∀ t ∈ rows11, t.1 ∈ menu true) := by decide +kernel
theorem size11 : (block true 4).length = 15 := by decide +kernel
def rows12 : List Test := [([.A],5),([.B,.B],6),([.C],6),([.B],5),([.C],5),([.B,.B,.B,.B],3)]
theorem set12 : rows12.Nodup ∧ (∀ t ∈ rows12, t.1 ∈ menu true) := by decide +kernel
theorem size12 : (block true 5).length = 6 := by decide +kernel
def rows13 : List Test := [([.A],6)]
theorem set13 : rows13.Nodup ∧ (∀ t ∈ rows13, t.1 ∈ menu true) := by decide +kernel
theorem size13 : (block true 6).length = 1 := by decide +kernel
def rows14 : List Test := [([.A],0)]
theorem set14 : rows14.Nodup ∧ (∀ t ∈ rows14, t.1 ∈ menu false) := by decide +kernel
theorem size14 : (block false 0).length = 1 := by decide +kernel
def rows15 : List Test := [([.A],1),([.B,.B],0),([.B],1),([.B,.B,.B,.B],3)]
theorem set15 : rows15.Nodup ∧ (∀ t ∈ rows15, t.1 ∈ menu false) := by decide +kernel
theorem size15 : (block false 1).length = 4 := by decide +kernel
def rows16 : List Test := [([.A],2),([.B],1),([.B],3),([.B],2),([.B,.B,.B],3),([.B,.B,.B,.B],0),([.A,.B,.B],2),([.A,.A,.A,.A],3),([.B,.B,.B,.B],4)]
theorem set16 : rows16.Nodup ∧ (∀ t ∈ rows16, t.1 ∈ menu false) := by decide +kernel
theorem size16 : (block false 2).length = 9 := by decide +kernel
def rows17 : List Test := [([.A],3),([.B],4),([.B],2),([.B],3),([.B,.B,.B],3),([.B,.B],5),([.B,.A],1),([.A,.B,.B,.B],1),([.A,.A,.B],4),([.B,.A,.A],3),([.B,.B,.B,.B],2),([.B,.B,.B,.B],6)]
theorem set17 : rows17.Nodup ∧ (∀ t ∈ rows17, t.1 ∈ menu false) := by decide +kernel
theorem size17 : (block false 3).length = 12 := by decide +kernel
def rows18 : List Test := [([.A],4),([.B],5),([.B],3),([.B],4),([.B,.B,.B],3),([.B,.B,.B,.B],6),([.A,.B,.B],4),([.A,.A,.A,.A],3),([.B,.B,.B,.B],2)]
theorem set18 : rows18.Nodup ∧ (∀ t ∈ rows18, t.1 ∈ menu false) := by decide +kernel
theorem size18 : (block false 4).length = 9 := by decide +kernel
def rows19 : List Test := [([.A],5),([.B,.B],6),([.B],5),([.B,.B,.B,.B],3)]
theorem set19 : rows19.Nodup ∧ (∀ t ∈ rows19, t.1 ∈ menu false) := by decide +kernel
theorem size19 : (block false 5).length = 4 := by decide +kernel
def rows20 : List Test := [([.A],6)]
theorem set20 : rows20.Nodup ∧ (∀ t ∈ rows20, t.1 ∈ menu false) := by decide +kernel
theorem size20 : (block false 6).length = 1 := by decide +kernel
def rows21 : List Test := [([.A],0)]
theorem set21 : rows21.Nodup ∧ (∀ t ∈ rows21, t.1 ∈ menu true) := by decide +kernel
theorem size21 : (block true 0).length = 1 := by decide +kernel
def rows22 : List Test := [([.A],1),([.B,.B],0),([.C],0),([.B],1),([.C],1),([.B,.B,.B,.B],3)]
theorem set22 : rows22.Nodup ∧ (∀ t ∈ rows22, t.1 ∈ menu true) := by decide +kernel
theorem size22 : (block true 1).length = 6 := by decide +kernel
def rows23 : List Test := [([.A],2),([.B],1),([.C],1),([.C],3),([.B],3),([.C,.B],2),([.B,.C,.B],1),([.C],2),([.C,.B],3),([.B,.C],3),([.A,.A,.B,.B],3),([.A,.A,.A,.C],3),([.B,.B,.B,.B],2),([.A,.A,.C],2),([.A,.A,.B],1)]
theorem set23 : rows23.Nodup ∧ (∀ t ∈ rows23, t.1 ∈ menu true) := by decide +kernel
theorem size23 : (block true 2).length = 15 := by decide +kernel
def rows24 : List Test := [([.A],3),([.B],4),([.C],4),([.C],2),([.B],2),([.C,.B],3),([.C,.B],5),([.C,.B],1),([.B,.C],4),([.B,.C],2),([.B,.B],1),([.C,.B],2),([.A,.A,.A,.A],3),([.C,.B],4),([.B,.C,.B],3),([.A,.A,.B,.B],3),([.A,.A,.B,.B],4),([.A,.A,.C],5),([.B,.B,.C,.B],2),([.B,.B,.B,.B],2)]
theorem set24 : rows24.Nodup ∧ (∀ t ∈ rows24, t.1 ∈ menu true) := by decide +kernel
theorem size24 : (block true 3).length = 20 := by decide +kernel
def rows25 : List Test := [([.A],4),([.B],5),([.C],5),([.C],3),([.B],3),([.B,.C],4),([.B,.C,.B],5),([.C],4),([.C,.B],3),([.B,.C],3),([.A,.A,.B,.B],3),([.A,.A,.A,.C],3),([.B,.B,.B,.B],4),([.B,.B,.C,.B],2),([.A,.A,.B],5)]
theorem set25 : rows25.Nodup ∧ (∀ t ∈ rows25, t.1 ∈ menu true) := by decide +kernel
theorem size25 : (block true 4).length = 15 := by decide +kernel
def rows26 : List Test := [([.A],5),([.B,.B],6),([.C],6),([.B],5),([.C],5),([.B,.B,.B,.B],3)]
theorem set26 : rows26.Nodup ∧ (∀ t ∈ rows26, t.1 ∈ menu true) := by decide +kernel
theorem size26 : (block true 5).length = 6 := by decide +kernel
def rows27 : List Test := [([.A],6)]
theorem set27 : rows27.Nodup ∧ (∀ t ∈ rows27, t.1 ∈ menu true) := by decide +kernel
theorem size27 : (block true 6).length = 1 := by decide +kernel
def check0 (M : Letter → NatM) :=
  compareBlock M false 0 rows0 columns0 &&
  compareBlock M false 1 rows1 columns1 &&
  compareBlock M false 2 rows2 columns2 &&
  compareBlock M false 3 rows3 columns3 &&
  compareBlock M false 4 rows4 columns4 &&
  compareBlock M false 5 rows5 columns5 &&
  compareBlock M false 6 rows6 columns6
theorem rank0 (b k : ℝ) (nk : k ≠ 0) (par : params false b k)
    (h : check0 (kernels false) = true) : endpointRank b k nk false = 40 := by
  simp only [check0,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
  apply certified_rank (e:=false)
  intro m
  have cases7 : ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
  rcases cases7 m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via_list rows0 columns0 size0 rfl set0.2 robust0 (checker_sound nk par h0)
  · exact via_list rows1 columns1 size1 rfl set1.2 robust1 (checker_sound nk par h1)
  · exact via_list rows2 columns2 size2 rfl set2.2 robust2 (checker_sound nk par h2)
  · exact via_list rows3 columns3 size3 rfl set3.2 robust3 (checker_sound nk par h3)
  · exact via_list rows4 columns4 size4 rfl set4.2 robust4 (checker_sound nk par h4)
  · exact via_list rows5 columns5 size5 rfl set5.2 robust5 (checker_sound nk par h5)
  · exact via_list rows6 columns6 size6 rfl set6.2 robust6 (checker_sound nk par h6)
def check1 (M : Letter → NatM) :=
  compareBlock M true 0 rows7 columns7 &&
  compareBlock M true 1 rows8 columns8 &&
  compareBlock M true 2 rows9 columns9 &&
  compareBlock M true 3 rows10 columns10 &&
  compareBlock M true 4 rows11 columns11 &&
  compareBlock M true 5 rows12 columns12 &&
  compareBlock M true 6 rows13 columns13
theorem rank1 (b k : ℝ) (nk : k ≠ 0) (par : params false b k)
    (h : check1 (kernels false) = true) : endpointRank b k nk true = 64 := by
  simp only [check1,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
  apply certified_rank (e:=true)
  intro m
  have cases7 : ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
  rcases cases7 m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via_list rows7 columns7 size7 rfl set7.2 robust7 (checker_sound nk par h0)
  · exact via_list rows8 columns8 size8 rfl set8.2 robust8 (checker_sound nk par h1)
  · exact via_list rows9 columns9 size9 rfl set9.2 robust9 (checker_sound nk par h2)
  · exact via_list rows10 columns10 size10 rfl set10.2 robust10 (checker_sound nk par h3)
  · exact via_list rows11 columns11 size11 rfl set11.2 robust11 (checker_sound nk par h4)
  · exact via_list rows12 columns12 size12 rfl set12.2 robust12 (checker_sound nk par h5)
  · exact via_list rows13 columns13 size13 rfl set13.2 robust13 (checker_sound nk par h6)
def check2 (M : Letter → NatM) :=
  compareBlock M false 0 rows14 columns14 &&
  compareBlock M false 1 rows15 columns15 &&
  compareBlock M false 2 rows16 columns16 &&
  compareBlock M false 3 rows17 columns17 &&
  compareBlock M false 4 rows18 columns18 &&
  compareBlock M false 5 rows19 columns19 &&
  compareBlock M false 6 rows20 columns20
theorem rank2 (b k : ℝ) (nk : k ≠ 0) (par : params true b k)
    (h : check2 (kernels true) = true) : endpointRank b k nk false = 40 := by
  simp only [check2,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
  apply certified_rank (e:=false)
  intro m
  have cases7 : ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
  rcases cases7 m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via_list rows14 columns14 size14 rfl set14.2 robust14 (checker_sound nk par h0)
  · exact via_list rows15 columns15 size15 rfl set15.2 robust15 (checker_sound nk par h1)
  · exact via_list rows16 columns16 size16 rfl set16.2 robust16 (checker_sound nk par h2)
  · exact via_list rows17 columns17 size17 rfl set17.2 robust17 (checker_sound nk par h3)
  · exact via_list rows18 columns18 size18 rfl set18.2 robust18 (checker_sound nk par h4)
  · exact via_list rows19 columns19 size19 rfl set19.2 robust19 (checker_sound nk par h5)
  · exact via_list rows20 columns20 size20 rfl set20.2 robust20 (checker_sound nk par h6)
def check3 (M : Letter → NatM) :=
  compareBlock M true 0 rows21 columns21 &&
  compareBlock M true 1 rows22 columns22 &&
  compareBlock M true 2 rows23 columns23 &&
  compareBlock M true 3 rows24 columns24 &&
  compareBlock M true 4 rows25 columns25 &&
  compareBlock M true 5 rows26 columns26 &&
  compareBlock M true 6 rows27 columns27
theorem rank3 (b k : ℝ) (nk : k ≠ 0) (par : params true b k)
    (h : check3 (kernels true) = true) : endpointRank b k nk true = 64 := by
  simp only [check3,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
  apply certified_rank (e:=true)
  intro m
  have cases7 : ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
  rcases cases7 m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact via_list rows21 columns21 size21 rfl set21.2 robust21 (checker_sound nk par h0)
  · exact via_list rows22 columns22 size22 rfl set22.2 robust22 (checker_sound nk par h1)
  · exact via_list rows23 columns23 size23 rfl set23.2 robust23 (checker_sound nk par h2)
  · exact via_list rows24 columns24 size24 rfl set24.2 robust24 (checker_sound nk par h3)
  · exact via_list rows25 columns25 size25 rfl set25.2 robust25 (checker_sound nk par h4)
  · exact via_list rows26 columns26 size26 rfl set26.2 robust26 (checker_sound nk par h5)
  · exact via_list rows27 columns27 size27 rfl set27.2 robust27 (checker_sound nk par h6)
def checkAll (z : Bool) : Bool :=
  let M := kernels z
  if z then check2 M && check3 M else check0 M && check1 M
theorem sampled_designs (z : Bool) (b k : ℝ) (nk : k ≠ 0) (par : params z b k)
    (h : checkAll z = true) : endpointRank b k nk false = 40 ∧ endpointRank b k nk true = 64 := by
  cases z <;> simp only [checkAll, Bool.false_eq_true, if_false, if_true,Bool.and_eq_true] at h
  · exact ⟨rank0 b k nk par h.1,rank1 b k nk par h.2⟩
  · exact ⟨rank2 b k nk par h.1,rank3 b k nk par h.2⟩
end Kinetic.Uniform.Grid
