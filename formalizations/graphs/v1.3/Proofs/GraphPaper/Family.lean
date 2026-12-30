import GraphPaper.Logic
import GraphPaper.Pins
namespace SC.Pins
set_option maxHeartbeats 1500000
variable {n : Nat}
theorem markers {a m : Nat} (hn : 3 ≤ n) (ha : a ≤ 1) :
    Y (host n) 5 a m ↔ n+5 ≤ m ∧ m < 2*n+4 := by
  simp only [Y,host,edges]
  omega

theorem outside {a u : Nat} (hn : 3 ≤ n) (ha : a ≤ 1) :
    X (host n) 5 a u ↔ u < n+5 := by
  rw [X,markers hn ha]
  simp only [host]
  omega

theorem cross {u m : Nat} (hn : 3 ≤ n) (hu : u < n+5) (hm : n+5 ≤ m) :
    (host n).E u m ↔ u ≤ 2 ∨ (5 ≤ u ∧ u+n ≤ m) := by
  simp only [host,edges]
  omega
theorem loss {a u v m : Nat} (hn : 3 ≤ n) (ha : a ≤ 1) :
    D (host n) 5 a u v m ↔ 5 ≤ u ∧ u < n+4 ∧ v = u+1 ∧ m = u+n := by
  rw [D,outside hn ha,outside hn ha,markers hn ha]
  constructor
  · rintro ⟨hu,hv,⟨hm,hm'⟩,uv,um,vm⟩
    rw [cross hn hu hm] at um
    rw [cross hn hv hm] at vm
    have := uv.2
    unfold edges at this
    omega
  · rintro ⟨l,r,rfl,rfl⟩
    have hu : u < n+5 := by omega
    have hv : u+1 < n+5 := by omega
    have hm : n+5 ≤ u+n := by omega
    refine ⟨hu,hv,⟨hm,by omega⟩,⟨by omega,.inl (.inr (.inr (.inl ⟨l,rfl,hv⟩)))⟩,?_,?_⟩
    · rw [cross hn hu hm]; omega
    · rw [cross hn hv hm]; omega

theorem hostA {a : Nat} (hn : 3 ≤ n) (ha : a ≤ 1) : A (host n) 5 a (n+4) := by
  refine ⟨?_,?_,?_⟩
  · intro m ym e
    rw [markers hn ha] at ym
    rw [cross hn (by omega) ym.1] at e
    omega
  · intro u v m k xu xv ym yk uv d e
    rw [markers hn ha] at ym yk
    rw [outside hn ha] at xu xv
    rw [cross hn xu ym.1,cross hn xv ym.1] at d
    rw [cross hn xu yk.1,cross hn xv yk.1] at e
    have := uv.2
    unfold edges at this
    omega
  · rintro m v w ⟨u,d⟩ ⟨k,e⟩
    rw [loss hn ha] at d e
    omega

theorem hostB {a : Nat} (hn : 3 ≤ n) (ha : a ≤ 1) : B (host n) 5 a (n+4) := by
  refine ⟨⟨6, 5+n, (loss hn ha).mpr ⟨by omega,by omega,rfl,rfl⟩⟩,?_⟩
  rintro v ne ⟨u,m,h⟩
  rw [loss hn ha] at h
  exact ⟨v+1,v+n,(loss hn ha).mpr ⟨by omega,by omega,rfl,rfl⟩⟩

theorem hostP {a : Nat} (hn : 3 ≤ n) (ha : a ≤ 1) : P (host n) 5 a (n+4) := by
  let b := 1-a
  refine ⟨?_,?_,?_,?_,?_,?_,⟨2,b,6,?_⟩,?_,?_,⟨n+3,3,4,?_⟩⟩ <;>
    (try simp [host,edges,b]) <;> (repeat' apply And.intro) <;> omega
theorem parameter_iff {s a t : Nat} (hn : 3 ≤ n) :
    P (host n) s a t ↔ s = 5 ∧ a ≤ 1 ∧ t = n+4 := by
  constructor
  · intro h
    obtain ⟨e,i,j,_⟩ := pin hn (fun _ q => q) rfl h
    exact ⟨e,i,j⟩
  · rintro ⟨rfl,h,rfl⟩
    exact hostP hn h
end SC.Pins
namespace SC

theorem host_minimal {n : Nat} (hn : 3 ≤ n) : Minimal (host n) := by
  refine ⟨⟨5,0,n+4,Pins.hostP hn (by omega),fun _ => Pins.hostB hn (by omega)⟩,?_⟩
  rintro S ⟨s,a,t,p,h⟩
  obtain ⟨rfl,ha,rfl,small,_⟩ := Pins.pin (G := restrict (host n) S) hn (fun _ q => q.1) rfl p
  let f := inc (host n) S
  have b := h (pullA f p.1 p.2.1 p.2.2.1 (Pins.hostA hn ha))
  have keep (i : Nat) (lo : 5 ≤ i) (hi : i < n+4) : S (i+1) ∧ S (i+n) := by
    have step : ∃ v, Step (restrict (host n) S) 5 a i v := by
      induction i with
      | zero => omega
      | succ i ih =>
        by_cases e : 5 = i+1
        · exact e ▸ b.1
        obtain ⟨v,m,d⟩ := ih (by omega) (by omega)
        have c := (Pins.loss hn ha).mp (mapD f p.1 p.2.1 d)
        have q : v = i+1 := c.2.2.1
        subst v
        exact b.2 _ (by omega) ⟨_,_,d⟩
    obtain ⟨v,m,d⟩ := step
    have c := (Pins.loss hn ha).mp (mapD f p.1 p.2.1 d)
    have q : v = i+1 := c.2.2.1
    have k : m = i+n := c.2.2.2
    subst v m
    exact ⟨d.2.1.1.2,d.2.2.1.1.2⟩
  intro v hv
  change v < 2*n+4 at hv
  by_cases h₁ : v ≤ 5
  · exact (small v h₁).2
  by_cases h₂ : v ≤ n+4
  · have eq : v - 1 + 1 = v := by omega
    exact eq ▸ (keep (v-1) (by omega) (by omega)).1
  · have eq : v - n + n = v := by omega
    exact eq ▸ (keep (v-n) (by omega) (by omega)).2

theorem syntactic_minimal {n} (hn : 3 ≤ n) : SMinimal (host n) phi := by
  obtain ⟨f,g⟩ := host_minimal hn
  exact ⟨(semPhi _).mpr f,fun S h => g S ((semPhi _).mp h)⟩
theorem host_order (n : Nat) : HasOrder (host n) (2*n+4) :=
  ⟨List.range _,List.nodup_range,fun _ => List.mem_range,List.length_range⟩
end SC
