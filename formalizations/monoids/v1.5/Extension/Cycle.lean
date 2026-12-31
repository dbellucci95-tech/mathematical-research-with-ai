import Common

noncomputable section
namespace Mono.Power.Lift
universe u
variable {A H : Type u} [LinearOrder H] {F : H → List A → H} {w : List A}

/-- Two commuting words are powers of the same word. Strip the shorter
prefix and run the Euclidean algorithm on lengths. -/
theorem common_power (x y : List A) (eq : x ++ y = y ++ x) :
    ∃ (r : List A) (m n : ℕ), x = pw r m ∧ y = pw r n := by
  by_cases hx : x = []
  · exact ⟨y,0,1,hx,by simp [pw]⟩
  by_cases hy : y = []
  · exact ⟨x,1,0,by simp [pw],hy⟩
  have px := List.length_pos_iff.mpr hx
  have py := List.length_pos_iff.mpr hy
  rcases List.append_eq_append_iff.mp eq with ⟨t,a,b⟩ | ⟨t,a,b⟩
  · have lt : x.length + t.length < x.length + y.length := by
      rw [a,List.length_append]
      omega
    obtain ⟨r,m,n,hx,ht⟩ := common_power x t (a.symm.trans b)
    exact ⟨r,m,m+n,hx,by rw [a,hx,ht,pw_add]⟩
  · have lt : y.length + t.length < x.length + y.length := by
      rw [a,List.length_append]
      omega
    obtain ⟨r,m,n,hy,ht⟩ := common_power y t (a.symm.trans b)
    exact ⟨r,m+n,m,by rw [a,hy,ht,pw_add],hy⟩
termination_by x.length + y.length

theorem no_cut (hp : Primitive w) (k : ℕ) (h0 : 0 < k) (hk : k < w.length)
    (rot : w.drop k ++ w.take k = w) : False := by
  have eq := (List.take_append_drop k w).trans rot.symm
  obtain ⟨r,m,n,hm,hn⟩ := common_power _ _ eq
  have pm : 0 < m := by
    by_contra hs
    rw [show m = 0 by omega,pw] at hm
    have le := congrArg List.length hm
    rw [List.length_take_of_le hk.le,List.length_nil] at le
    omega
  have pn : 0 < n := by
    by_contra hs
    rw [show n = 0 by omega,pw] at hn
    have le := congrArg List.length hn
    rw [List.length_drop,List.length_nil] at le
    omega
  apply hp.2
  refine ⟨r,m+n-2,?_⟩
  rw [Nat.sub_add_cancel (by omega : 2 ≤ m+n),pw_add,←hm,←hn,List.take_append_drop]

/-- If each visited state fixes its outgoing letter, then two visits
yield identical continuations until the later one reaches the end. -/
theorem follow (d : Action w F) (g : H)
    (same : ∀ i j : ℕ, i < j → j < w.length → F g (w.take i) = F g (w.take j) →
      w[i]? = w[j]?) (i j : ℕ) (ij : i < j)
    (e : F g (w.take i) = F g (w.take j)) (t : ℕ) (bound : j+t ≤ w.length) :
    F g (w.take (i+t)) = F g (w.take (j+t)) ∧
    (w.drop i).take t = (w.drop j).take t := by
  induction t with
  | zero => exact ⟨e,by simp⟩
  | succ t ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    have a := same (i+t) (j+t) (by omega) (by omega) u
    constructor
    · rw [← Nat.add_assoc,← Nat.add_assoc,List.take_succ,List.take_succ,
        d.mul,d.mul,u,a]
    · rw [List.take_succ,List.take_succ,List.getElem?_drop,List.getElem?_drop,v,a]

theorem different (d : Action w F) (hp : Primitive w) (g : H)
    (h : ¬Set.InjOn (fun i : ℕ => F g (w.take i)) (Set.Iio w.length)) :
    ∃ i j : ℕ, i < j ∧ j < w.length ∧ F g (w.take i) = F g (w.take j) ∧ w[i]? ≠ w[j]? := by
  by_contra nh
  have same : ∀ i j : ℕ, i < j → j < w.length → F g (w.take i) = F g (w.take j) →
      w[i]? = w[j]? := by
    intro i j ij jl e
    by_contra ne
    exact nh ⟨i,j,ij,jl,e,ne⟩
  have back (i j : ℕ) (ij : i < j) (jl : j < w.length)
      (e : F g (w.take i) = F g (w.take j)) :
      F g (w.take (i+(w.length-j))) = g ∧
      (w.drop i).take (w.length-j) = w.drop j := by
    have r := follow d g same i j ij e (w.length-j) (by omega)
    rw [Nat.add_sub_of_le jl.le,List.take_of_length_le le_rfl,d.root,
      List.take_of_length_le (List.length_drop.le)] at r
    exact r
  have loop (k : ℕ) (hk : 0 < k) (kl : k < w.length)
      (e : F g (w.take k) = g) : F g (w.take (w.length-k)) = g ∧
      w.take (w.length-k) = w.drop k := by
    have r := back 0 k hk kl (by rw [List.take_zero,d.nil,e])
    simpa only [Nat.zero_add,List.drop_zero] using r
  have impossible (i j : ℕ) (ij : i < j) (jl : j < w.length)
      (e : F g (w.take i) = F g (w.take j)) : False := by
    let k := i+(w.length-j)
    have kp : 0 < k := by unfold k; omega
    have kl : k < w.length := by unfold k; omega
    have r := loop k kp kl (back i j ij jl e).1
    have s := loop (w.length-k) (by omega) (by omega) r.1
    rw [show w.length-(w.length-k) = k by omega] at s
    apply no_cut hp k kp kl
    rw [←r.2,s.2,List.take_append_drop]
  apply h
  intro i hi j hj e
  rcases lt_trichotomy i j with ij | eq | ji
  · exact (impossible i j ij hj e).elim
  · exact eq
  · exact (impossible j i ji hi e.symm).elim

end Mono.Power.Lift
