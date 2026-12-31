import MonoidPaper.Free
namespace Mono
set_option autoImplicit false
universe u
variable {A : Type u} {r a b l q t s : List A}

def Initial (r l : List A) := ∀ a, a ++ r <+: l ++ r → a = l
def Terminal (r q : List A) := ∀ t, Returns r t → t <+: q → t = []
def inContext (l r q : List A) (p : List (Delta r)) := l ++ r ++ expand p ++ q

theorem suffix_long_return (r a : List A) : Returns r (a ++ r) :=
  (List.suffix_append a r).trans (List.suffix_append _ _)

theorem return_long_iff (le : r.length ≤ t.length) : Returns r t ↔ r <:+ t :=
  ⟨fun h => suffix_cancel h le, fun h => h.trans (List.suffix_append _ _)⟩

theorem unbordered_iff (h : Unbordered r) (ne : t ≠ []) : Returns r t ↔ r <:+ t :=
  ⟨fun g => (return_long_iff (no_short_return h g ne)).mp g,
   fun g => g.trans (List.suffix_append _ _)⟩

theorem expand_append (p v : List (Delta r)) :
    expand (p++v) = expand p ++ expand v := by
  simp [expand]

theorem initial_split (r a : List A) :
    ∃ l, Initial r l ∧ ∃ p : List (Delta r), a ++ r = l ++ r ++ expand p := by
  obtain ⟨l,le,hl⟩ := shortest_word (fun v => v ++ r <+: a ++ r)
    ⟨a,List.prefix_refl _⟩
  have ini : Initial r l := by
    intro w h
    have low := hl w (h.trans le)
    have e := h.eq_of_length_le (by simp; omega)
    exact List.append_cancel_right e
  obtain ⟨t,he⟩ := le
  have ret : Returns r t := by
    apply suffix_cancel (x:=l) _ (by simp)
    rw [← List.append_assoc,he]
    exact List.suffix_append _ _
  obtain ⟨p,hp⟩ := expand_exists ret
  exact ⟨l,ini,p,by rw [hp,he]⟩

theorem terminal_split (r b : List A) :
    ∃ q, Terminal r q ∧ ∃ p : List (Delta r), b = expand p ++ q := by
  obtain ⟨q,⟨t,ret,eq⟩,lo⟩ := shortest_word (fun q => ∃ t, Returns r t ∧ b = t ++ q)
    ⟨b,[],by simp [Returns],rfl⟩
  obtain ⟨p,hp⟩ := expand_exists ret
  refine ⟨q,?_,p,by rw [hp,eq]⟩
  rintro s hs ⟨u,eu⟩
  have low := lo u ⟨t++s,(return_append ret).mpr hs,by rw [List.append_assoc,eu,eq]⟩
  rw [← eu,List.length_append] at low
  exact List.length_eq_zero_iff.mp (by omega)

theorem initial_unique (h : Initial r a) (g : Initial r b)
    (e : a ++ r ++ t = b ++ r ++ s) : a = b := by
  rcases List.append_eq_append_iff.mp e with ⟨w,ew,_⟩ | ⟨w,ew,_⟩
  · exact g a ⟨w,ew.symm⟩
  · exact (h b ⟨w,ew.symm⟩).symm

theorem terminal_unique (h : Terminal r a) (g : Terminal r b)
    (ht : Returns r t) (hs : Returns r s) (e : t ++ a = s ++ b) : t = s ∧ a = b := by
  rcases List.append_eq_append_iff.mp e with ⟨w,k,eq⟩ | ⟨w,k,eq⟩
  · subst s
    have := h w ((return_append ht).mp hs) ⟨b,eq.symm⟩
    subst w
    simp_all
  · subst t
    have := g w ((return_append hs).mp ht) ⟨a,eq.symm⟩
    subst w
    simp_all

theorem coordinates_exist (r a b : List A) :
    ∃ l q, Initial r l ∧ Terminal r q ∧
      ∃ p : List (Delta r), a ++ r ++ b = inContext l r q p := by
  obtain ⟨l,hl,p,hp⟩ := initial_split r a
  obtain ⟨q,hq,v,hv⟩ := terminal_split r b
  exact ⟨l,q,hl,hq,p++v,by simp [hp,hv,inContext,expand_append]⟩

theorem coordinates_unique {p v : List (Delta r)}
    (i : Initial r l) (j : Initial r a) (k : Terminal r q) (m : Terminal r b)
    (e : inContext l r q p = inContext a r b v) :
    l = a ∧ q = b ∧ p = v := by
  unfold inContext at e
  rw [List.append_assoc (l ++ r), List.append_assoc (a ++ r)] at e
  have le := initial_unique i j e
  subst a
  obtain ⟨h,g⟩ := terminal_unique k m (expanded_returns p) (expanded_returns v) (List.append_cancel_left e)
  exact ⟨rfl,g,expand_injective _ _ h⟩

theorem rel_context {x y : List A} (h : Rel x y a b) (l q : List A) :
    Rel x y (l ++ a ++ q) (l ++ b ++ q) := by
  induction h with
  | same => exact .same _
  | step t s => simpa [List.append_assoc] using (Rel.step (x:=x) (y:=y) (l ++ t) (s ++ q))
  | flip _ ih => exact .flip ih
  | chain _ _ ih ih' => exact .chain ih ih'

theorem rel_product {x y : List A} (h : Rel x y a b) (k : Rel x y l q) :
    Rel x y (a ++ l) (b ++ q) :=
  .chain (rel_context h [] l) (by simpa using rel_context k b [])

theorem lift_relation {p v u w : List (Delta r)}
    (h : Rel p v u w) (l q : List A) :
    Rel (r ++ expand p) (r ++ expand v) (inContext l r q u) (inContext l r q w) := by
  induction h with
  | same => exact .same _
  | step t s =>
    obtain ⟨a,ha⟩ := expanded_returns t
    have z := Rel.step (x:=r ++ expand p) (y:=r ++ expand v) (l++a) (expand s ++ q)
    simp only [inContext,expand_append,List.append_assoc]
    simp only [List.append_assoc] at z
    rw [← List.append_assoc a r,← List.append_assoc a r,ha] at z
    simpa [List.append_assoc] using z
  | flip _ ih => exact .flip ih
  | chain _ _ ih ih' => exact .chain ih ih'

def Related (r : List A) (p v : List (Delta r)) (x y : List A) :=
  x = y ∨ ∃ l q, Initial r l ∧ Terminal r q ∧ ∃ u w,
    x = inContext l r q u ∧ y = inContext l r q w ∧ Rel p v u w

theorem descend_relation {p v : List (Delta r)} {x y : List A}
    (h : Rel (r ++ expand p) (r ++ expand v) x y) : Related r p v x y := by
  induction h with
  | same => exact .inl rfl
  | step t s =>
    obtain ⟨l,hl,u,hu⟩ := initial_split r t
    obtain ⟨q,hq,w,hw⟩ := terminal_split r s
    right
    refine ⟨l,q,hl,hq,u++p++w,u++v++w,?_,?_,.step _ _⟩ <;>
      rw [← List.append_assoc t r,hu,hw] <;> simp [inContext,expand_append,List.append_assoc]
  | flip _ ih =>
    rcases ih with eq | ⟨l,q,i,k,u,w,h,g,d⟩
    · exact .inl eq.symm
    · exact .inr ⟨l,q,i,k,w,u,g,h,.flip d⟩
  | chain _ _ ih ih' =>
    rcases ih with rfl | ⟨l,q,i,k,u,w,h,g,d⟩
    · exact ih'
    rcases ih' with rfl | ⟨a,b,j,m,t,s,f,o,c⟩
    · exact .inr ⟨l,q,i,k,u,w,h,g,d⟩
    obtain ⟨rfl,rfl,rfl⟩ := coordinates_unique i j k m (g.symm.trans f)
    exact .inr ⟨l,q,i,k,u,s,h,o,.chain d c⟩

theorem presentation_coordinates {p v u w : List (Delta r)}
    (i : Initial r l) (j : Initial r a) (k : Terminal r q) (m : Terminal r b) :
    Rel (r ++ expand p) (r ++ expand v) (inContext l r q u) (inContext a r b w) ↔
    l = a ∧ q = b ∧ Rel p v u w := by
  constructor
  · intro h
    rcases descend_relation h with e|⟨l',q',i',k',z,t,f,g,c⟩
    · obtain ⟨rfl,rfl,rfl⟩ := coordinates_unique i j k m e
      exact ⟨rfl,rfl,.same _⟩
    obtain ⟨rfl,rfl,rfl⟩ := coordinates_unique i i' k k' f
    obtain ⟨rfl,rfl,rfl⟩ := coordinates_unique j i m k g
    exact ⟨rfl,rfl,c⟩
  · rintro ⟨rfl,rfl,h⟩
    exact lift_relation h l q
end Mono
