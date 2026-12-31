import MonoUnbordered
/-!
Integer charges of elementary changes with a prescribed outside prefix.
Walk carries the signed charge and the exact number of changes.
-/
namespace Mono.Signed
universe u
variable {A : Type u} {a b i j : A} {x y u v w l p tag : List A}
variable {g : Vert A → Int} {n m : Nat} {c d : Int}

inductive Walk (tag x y : List A) (g : Vert A → Int) (l : List A) :
    List A → List A → Nat → Int → Prop
 | same (u) : Walk tag x y g l u u 0 0
 | move (p t z : List A) (eq : l ++ p = z ++ tag) :
     Walk tag x y g l (p ++ x ++ t) (p ++ y ++ t) 1 (g (z,PUnit.unit,t))
 | flip {u v n c} : Walk tag x y g l u v n c → Walk tag x y g l v u n (-c)
 | join {u v w n m c d} : Walk tag x y g l u v n c → Walk tag x y g l v w m d →
      Walk tag x y g l u w (n+m) (c+d)

/-- At this cut no nonempty suffix of l is a prefix of tag. -/
def Clear (tag l : List A) := ∀ s, s <:+ l → s <+: tag → s = []

theorem Clear.left (c : Clear tag l) (le : tag.length ≤ l.length)
    (w : List A) : Clear tag (w ++ l) := by
  intro s h k
  apply c s _ k
  rcases List.suffix_or_suffix_of_suffix h (List.suffix_append w l) with q|q
  · exact q
  rw [q.eq_of_length_le (Nat.le_trans k.length_le le)]
  exact ⟨[],rfl⟩

theorem Clear.localize (cl : Clear tag l) {s z : List A} (eq : l ++ s = z ++ tag) :
    ∃ r, z = l ++ r ∧ s = r ++ tag := by
  rcases List.append_eq_append_iff.mp eq with a|⟨t,h,k⟩
  · exact a
  have E := cl t ⟨z,h.symm⟩ ⟨s,k.symm⟩
  subst t
  exact ⟨[],by simpa using h.symm,k.symm⟩

theorem Walk.rel (h : Walk tag x y g l u v n c) (cl : Clear tag l) :
    Rel (tag++x) (tag++y) u v := by
  induction h with
  | same => exact .same _
  | move p t z eq =>
    obtain ⟨r,_,rfl⟩ := cl.localize eq
    simpa only [List.append_assoc] using
      (Rel.step (x:=tag++x) (y:=tag++y) r t)
  | flip _ q => exact .flip q
  | join _ _ k q => exact .chain k q

theorem Walk.of_rel (h : Rel (tag++x) (tag++y) u v) (g : Vert A → Int) :
    ∃ n c, Walk tag x y g [] u v n c := by
  induction h with
  | same => exact ⟨_,_,.same _⟩
  | step p t =>
    exact ⟨_,_,by simpa only [List.append_assoc] using
      (Walk.move (tag:=tag) (x:=x) (y:=y) (g:=g) (l:=[]) (p++tag) t p rfl)⟩
  | flip _ q => obtain ⟨n,c,r⟩ := q; exact ⟨_,_,.flip r⟩
  | chain _ _ k q =>
    obtain ⟨_,_,r⟩ := k
    obtain ⟨_,_,s⟩ := q
    exact ⟨_,_,.join r s⟩

theorem Walk.transport (hg : Respect (BasisRel (tag++x) (tag++y)) g)
    (h : Walk tag x y g l u v n c) (cl : Clear tag l) (e : Rel (tag++x) (tag++y) l p) :
    Walk tag x y g p u v n c := by
  induction h with
  | same => exact .same _
  | move s t z eq =>
    obtain ⟨r,rfl,rfl⟩ := cl.localize eq
    rw [hg (l ++ r,PUnit.unit,t) (p ++ r,PUnit.unit,t) ⟨rel_product e (.same r),rfl,.same _⟩]
    exact .move _ t _ (List.append_assoc _ _ _).symm
  | flip _ q => exact .flip q
  | join _ _ k q => exact .join k q

theorem Walk.prefix (h : Walk tag x y g (l ++ p) u v n c) :
    Walk tag x y g l (p ++ u) (p ++ v) n c := by
  induction h with
  | same => exact .same _
  | move s t z eq => simpa only [List.append_assoc] using
      (Walk.move (tag:=tag) (x:=x) (y:=y) (g:=g) (l:=l) (p ++ s) t z
        (by simpa only [List.append_assoc] using eq))
  | flip _ q => exact .flip q
  | join _ _ k q => exact .join k q

def Cancel (tag x y : List A) (g : Vert A → Int) (N : Nat) :=
  ∀ (l p u v : List A) (n : Nat) (c : Int), n < N →
  Walk tag x y g l (p ++ u) (p ++ v) n c → ∃ m, m ≤ n ∧ Walk tag x y g (l ++ p) u v m c

/-- At the head, either there is no crossing or only one needs to be retained. -/
inductive Head (a b : A) (tag x y : List A) (g : Vert A → Int) (l : List A) :
    List A → List A → Nat → Int → Prop
 | nil (n) : Head a b tag x y g l [] [] n 0
 | fixed {i u v n m c} (le : m ≤ n)
    (h : Walk tag (a::x) (b::y) g (l ++ [i]) u v m c) :
    Head a b tag x y g l (i::u) (i::v) n c
 | jump {i j u v n m k e f} (p q t z0 : List A) (anch : l = z0 ++ tag) (cost : Int)
    (side : (i = a ∧ j = b ∧ p = x ∧ q = y ∧ cost = g (z0,PUnit.unit,t)) ∨
            (i = b ∧ j = a ∧ p = y ∧ q = x ∧ cost = -g (z0,PUnit.unit,t)))
    (le : m+1+k ≤ n)
    (h : Walk tag (a::x) (b::y) g (l ++ [i]) u (p ++ t) m e)
    (r : Walk tag (a::x) (b::y) g (l ++ [j]) (q ++ t) v k f) :
    Head a b tag x y g l (i::u) (j::v) n (e+cost+f)

theorem Head.flip (h : Head a b tag x y g l u v n c) : Head a b tag x y g l v u n (-c) := by
  cases h with
  | nil => rw [Int.neg_zero]; exact .nil _
  | fixed e k => exact .fixed e k.flip
  | @jump i j u v n m k e f p q t z0 anch cost side le h r =>
    rw [show -(e+cost+f) = -f + -cost + -e by omega]
    refine .jump q p t z0 anch (-cost) ?_ (by omega) r.flip h.flip
    rcases side with ⟨i,j,p,q,c⟩|⟨i,j,p,q,c⟩
    · exact .inr ⟨j,i,q,p,by rw [c]⟩
    · exact .inl ⟨j,i,q,p,by rw [c,Int.neg_neg]⟩

theorem Head.join {N : Nat}
    (cx : Clear tag (tag++a::x)) (cy : Clear tag (tag++b::y))
    (ne : a ≠ b) (hg : Respect (BasisRel (tag++a::x) (tag++b::y)) g)
    (ih : Cancel tag (a::x) (b::y) g N)
    (h : Head a b tag x y g l u v n c) (k : Head a b tag x y g l v w m d)
    (le : n+m ≤ N) : Head a b tag x y g l u w (n+m) (c+d) := by
  cases h with
  | nil => cases k; rw [Int.add_zero]; exact .nil _
  | fixed left h =>
    cases k with
    | fixed right r => exact .fixed (by omega) (h.join r)
    | @jump i j u v n m k e f p q t z0 anch cost side right a b =>
      rw [← Int.add_assoc,← Int.add_assoc]
      exact .jump p q t z0 anch cost side (by omega) (h.join a) b
  | @jump i j u v n m k e f p q t z0 anch cost side left a1 a2 =>
    cases k with
    | fixed right r =>
      rw [Int.add_assoc (e+cost)]
      exact .jump p q t z0 anch cost side (by omega) a1 (a2.join r)
    | @jump j' z v' w' n' m' k' e' f' p' q' t' z1 anch' cost' side' right b1 b2 =>
      have same : z1 = z0 := List.append_cancel_right (anch'.symm.trans anch)
      subst z1
      have facts : z = i ∧ p' = q ∧ q' = p ∧ Rel (tag++a::x) (tag++b::y) (l++[j]++q) (l++[i]++p) ∧
          Clear tag (l++[j]++q) := by
        rcases side with ⟨rfl,rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl,rfl,_⟩ <;>
          rcases side' with ⟨e1,e2,e3,e4,_⟩|⟨e1,e2,e3,e4,_⟩
        · exact False.elim (ne e1.symm)
        · refine ⟨e2,e3,e4,?_,?_⟩
          · simpa [anch] using (Rel.step (x:=tag++i::p) (y:=tag++j::q) z0 []).flip
          · simpa [anch] using cy.left (by simp) z0
        · refine ⟨e2,e3,e4,?_,?_⟩
          · simpa [anch] using (Rel.step (x:=tag++j::q) (y:=tag++i::p) z0 [])
          · simpa [anch] using cx.left (by simp) z0
        · exact False.elim (ne e1)
      obtain ⟨rfl,rfl,rfl,r,clean⟩ := facts
      obtain ⟨len,bd,tmp⟩ := ih (l++[j]) _ t t' _ _ (by omega) (a2.join b1)
      have eq := hg (z0,PUnit.unit,t) (z0,PUnit.unit,t') ⟨.same _,rfl,tmp.rel clean⟩
      have drop : cost + cost' = 0 := by
        rcases side with ⟨i1,j1,_,_,e1⟩|⟨i1,j1,_,_,e1⟩ <;>
          rcases side' with ⟨j2,_,_,_,e2⟩|⟨j2,_,_,_,e2⟩
        · exact False.elim (ne (j2.symm.trans j1))
        · omega
        · omega
        · exact False.elim (ne (j1.symm.trans j2))
      rw [show e+cost+f+(e'+cost'+f') = e+(f+e')+f' by omega]
      exact .fixed (by omega) ((a1.join (tmp.transport hg clean r).prefix).join b2)
end Mono.Signed
