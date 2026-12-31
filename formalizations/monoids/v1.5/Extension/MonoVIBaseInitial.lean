import MonoVIBaseWalk
/-!
After stripping the common prefix of a relation, changes at the head must
 alternate. Under the clear-suffix hypothesis their intervening paths may
 be lifted through the opposite side, with the same signed charge.
-/
namespace Mono.Signed
universe u
variable {A : Type u} {a b i : A} {x y u v l tag : List A}
variable {g : Vert A → Int} {n N : Nat} {c : Int}

theorem head (cx : Clear tag (tag++a::x)) (cy : Clear tag (tag++b::y))
    (ne : a ≠ b) (hg : Respect (BasisRel (tag++a::x) (tag++b::y)) g)
    (ih : Cancel tag (a::x) (b::y) g N)
    (h : Walk tag (a::x) (b::y) g l u v n c) (le : n ≤ N) :
    Head a b tag x y g l u v n c := by
  induction h with
  | same w =>
    cases w with
    | nil => exact .nil _
    | cons i w => exact .fixed (Nat.le_refl _) (.same _)
  | move p t z eq =>
    cases p with
    | nil =>
      simpa using (Head.jump (tag:=tag) (a:=a) (b:=b) (x:=x) (y:=y) (g:=g) (l:=l)
        (i:=a) (j:=b) (n:=1) x y t z (by simpa using eq) (g (z,PUnit.unit,t))
          (.inl ⟨rfl,rfl,rfl,rfl,rfl⟩) (by decide : 0+1+0 ≤ 1) (.same _) (.same _))
    | cons i p =>
      exact .fixed (Nat.le_refl 1) (by simpa using
        (Walk.move (tag:=tag) (x:=a::x) (y:=b::y) (l:=l++[i]) (g:=g) p t z (by simpa using eq)))
  | flip _ z => exact (z le).flip
  | join _ _ k q => exact Head.join cx cy ne hg ih (k (by omega)) (q (by omega)) le

theorem strip (cx : Clear tag (tag++a::x)) (cy : Clear tag (tag++b::y))
    (ne : a ≠ b) (hg : Respect (BasisRel (tag++a::x) (tag++b::y)) g)
    (ih : Cancel tag (a::x) (b::y) g N)
    (h : Walk tag (a::x) (b::y) g l (i::u) (i::v) n c) (le : n ≤ N) :
    ∃ m, m ≤ n ∧ Walk tag (a::x) (b::y) g (l ++ [i]) u v m c := by
  cases head cx cy ne hg ih h le with
  | fixed bd k => exact ⟨_,bd,k⟩
  | jump _ _ _ _ _ _ s _ _ _ =>
    rcases s with ⟨u,v,_⟩|⟨u,v,_⟩
    · exact False.elim (ne (u.symm.trans v))
    · exact False.elim (ne (v.symm.trans u))

theorem cancel (cx : Clear tag (tag++a::x)) (cy : Clear tag (tag++b::y))
    (ne : a ≠ b) (hg : Respect (BasisRel (tag++a::x) (tag++b::y)) g)
    (N : Nat) : Cancel tag (a::x) (b::y) g N := by
  induction N with
  | zero => intro l p u v n c e; omega
  | succ N ih =>
    intro l p u v n c bd h
    induction p generalizing n l with
    | nil => exact ⟨n,Nat.le_refl _,by simpa using h⟩
    | cons i p recu =>
      obtain ⟨m,le,k⟩ := strip cx cy ne hg ih h (by omega)
      obtain ⟨k',small,j⟩ := recu (l++[i]) m (by omega) k
      exact ⟨k',Nat.le_trans small le,by simpa using j⟩

theorem loops_zero (cx : Clear tag (tag++a::x)) (cy : Clear tag (tag++b::y))
    (ne : a ≠ b) (hg : Respect (BasisRel (tag++a::x) (tag++b::y)) g)
    (h : Walk tag (a::x) (b::y) g l u u n c) : c = 0 := by
  obtain ⟨m,le,k⟩ := cancel cx cy ne hg (n+1) l u [] [] n c (Nat.lt_succ_self _)
    (by simpa using h)
  cases head cx cy ne hg (cancel cx cy ne hg n) k le
  rfl

theorem anchored_integrates (cx : Clear tag (tag++a::x)) (cy : Clear tag (tag++b::y))
    (ne : a ≠ b) : NoOverlap.Integrates (tag++a::x) (tag++b::y) := by
  intro g hg
  let R : Setoid (List A) := ⟨Rel (tag++a::x) (tag++b::y),⟨Rel.same,Rel.flip,Rel.chain⟩⟩
  let root (q : Quotient R) := Classical.choose (Quotient.exists_rep q)
  have root_eq (q : Quotient R) : Quotient.mk R (root q) = q :=
    Classical.choose_spec (Quotient.exists_rep q)
  have reach (w : List A) : ∃ c, ∃ n,
      Walk tag (a::x) (b::y) g [] w (root (Quotient.mk R w)) n c := by
    obtain ⟨n,c,k⟩ := Walk.of_rel (tag:=tag) (x:=a::x) (y:=b::y)
      (u:=w) (v:=root (Quotient.mk R w))
      (Quotient.exact (root_eq (Quotient.mk R w)).symm) g
    exact ⟨c,n,k⟩
  let f (w : List A) := Classical.choose (reach w)
  have path (w : List A) : ∃ n, Walk tag (a::x) (b::y) g [] w
      (root (Quotient.mk R w)) n (f w) := Classical.choose_spec (reach w)
  refine ⟨f,fun p t => ?_⟩
  obtain ⟨n,h⟩ := path (p ++ (tag++a::x) ++ t)
  obtain ⟨m,k⟩ := path (p ++ (tag++b::y) ++ t)
  have step : Walk tag (a::x) (b::y) g [] (p ++ (tag++a::x) ++ t)
      (p ++ (tag++b::y) ++ t) 1 (g (p,PUnit.unit,t)) := by
    simpa only [List.append_assoc] using
      (Walk.move (tag:=tag) (x:=a::x) (y:=b::y) (g:=g) (l:=[]) (p++tag) t p rfl)
  have E : Quotient.mk R (p ++ (tag++a::x) ++ t) = Quotient.mk R (p ++ (tag++b::y) ++ t) :=
    Quotient.sound (Rel.step p t)
  rw [E] at h
  have z := loops_zero cx cy ne hg ((step.join k).join h.flip)
  omega

theorem initial_integrates (ne : a ≠ b) : NoOverlap.Integrates (a::x) (b::y) :=
  anchored_integrates (tag:=[]) (x:=x) (y:=y)
    (fun _ _ h => h.eq_of_length_le (Nat.zero_le _))
    (fun _ _ h => h.eq_of_length_le (Nat.zero_le _)) ne

theorem initial_resolution (ha : Listed A) (ne : a ≠ b) :
    FreeInfinity (a::x) (b::y) :=
  resolution_two ha (NoOverlap.injective (initial_integrates ne))

theorem braid : FreeInfinity [true,false,true] [false,true,false] :=
  initial_resolution ⟨[true,false],by decide⟩ (by decide)
end Mono.Signed
