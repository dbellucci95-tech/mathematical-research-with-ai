import MonoVIBaseCycle

/-! Free cyclic action on contexts for a special relator w^(k+1).
No assumption on cancellativity of the monoid is made. -/
namespace Mono.Power
set_option autoImplicit false
universe u
variable {A : Type u} {x y w : List A} {k : Nat}

def pw (w : List A) : Nat → List A
| 0 => []
| i+1 => w ++ pw w i

theorem pw_add (w : List A) (i j : Nat) : pw w (i+j) = pw w i ++ pw w j := by
  induction i with
  | zero => simp [pw]
  | succ i ih => rw [Nat.succ_add,pw,ih,pw,List.append_assoc]

theorem pw_snoc (w : List A) (i : Nat) : pw w i ++ w = pw w (i+1) := by
  simpa [pw] using (pw_add w i 1).symm

theorem pw_mul (w : List A) (i j : Nat) : pw (pw w i) j = pw w (i*j) := by
  induction j with
  | zero => simp [pw]
  | succ j ih => rw [pw,ih,Nat.mul_succ,Nat.add_comm,pw_add]

theorem pw_cut (c : Rel x y w []) (i : Nat) : Rel x y (pw w i) [] := by
  induction i with
  | zero => exact .same _
  | succ i ih => exact rel_product c ih

def Side (w : List A) (k : Nat) (x y : List A) :=
  (x = pw w (k+1) ∧ y = []) ∨ (x = [] ∧ y = pw w (k+1))

theorem Side.cut (s : Side w k x y) : Rel x y (pw w (k+1)) [] := by
  have H : Rel x y x y := by simpa using Rel.step (x:=x) (y:=y) [] []
  rcases s with ⟨e,f⟩|⟨e,f⟩
  · simpa only [e,f] using H
  · simpa only [e,f] using H.flip

def rot (w : List A) (k : Nat) (i : Vert A) : Vert A :=
  (i.1++w,i.2.1,pw w k++i.2.2)

theorem turn_eq (w : List A) (k n : Nat) (i : Vert A) :
    Cycle.turn (rot w k) n i = (i.1++pw w n,i.2.1,pw (pw w k) n++i.2.2) := by
  induction n generalizing i with
  | zero => simp [Cycle.turn,pw]
  | succ n ih =>
    rw [Cycle.turn,ih]
    simp only [rot,List.append_assoc i.1,← List.append_assoc (pw (pw w k) n) (pw w k),
      pw_snoc]
    rfl

theorem period (s : Side w k x y) (i : Vert A) :
    BasisRel x y (Cycle.turn (rot w k) (k+1) i) i := by
  rw [turn_eq,pw_mul,Nat.mul_comm,← pw_mul]
  exact ⟨by simpa using rel_product (.same i.1) s.cut,rfl,
    by simpa using rel_product (pw_cut s.cut k) (.same i.2.2)⟩

def dist (w : List A) (k : Nat) (i : Vert A) := k - i.1.length / w.length % (k+1)

theorem div_pw (nw : w ≠ []) (l : List A) (n : Nat) :
    (l++pw w n).length / w.length = l.length / w.length + n := by
  induction n with
  | zero => simp [pw]
  | succ n ih =>
    rw [← pw_snoc,← List.append_assoc,List.length_append,
      Nat.add_div_right _ (List.length_pos_iff.mpr nw),ih,Nat.add_assoc]

theorem phase_rel (s : Side w k x y) (nw : w ≠ []) {l r : List A} (h : Rel x y l r) :
    l.length / w.length % (k+1) = r.length / w.length % (k+1) := by
  induction h with
  | same => rfl
  | flip _ ih => exact ih.symm
  | chain _ _ ih ih' => exact ih.trans ih'
  | step l t =>
    have e : (l++pw w (k+1)++t).length = (l++t++pw w (k+1)).length := by
      simp only [List.length_append]
      omega
    rcases s with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b,e,div_pw nw,Nat.add_mod_right,List.append_nil]

theorem distance_step (nw : w ≠ []) (k : Nat) (i : Vert A) :
    (dist w k i = 0 ∧ dist w k (rot w k i) = k) ∨ dist w k i = dist w k (rot w k i) + 1 := by
  simp only [dist,rot,List.length_append,Nat.add_div_right _ (List.length_pos_iff.mpr nw)]
  let l := i.1.length / w.length
  have le : l % (k+1) < k+1 := Nat.mod_lt _ (Nat.succ_pos _)
  have e : (l+1)%(k+1) = (l%(k+1)+1)%(k+1) := by
    rw [Nat.add_mod l 1,Nat.add_mod (l%(k+1)) 1,Nat.mod_mod]
  change (k - l % (k+1) = 0 ∧ k - (l+1) % (k+1) = k) ∨ k - l % (k+1) = k - (l+1) % (k+1) + 1
  rw [e]
  by_cases q : l%(k+1) = k
  · rw [q,Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : l%(k+1)+1 < k+1)]
    omega

theorem cycle (s : Side w k x y) (nw : w ≠ []) :
    Cycle.Data x y k (rot w k) (dist w k) where
  respects i j h := ⟨rel_product h.1 (.same w),h.2.1,rel_product (.same _) h.2.2⟩
  commutes l t i := by simp [rot,act]
  period := period s
  descends i j h := by unfold dist; rw [phase_rel s nw h.1]
  next := distance_step nw k
end Mono.Power
