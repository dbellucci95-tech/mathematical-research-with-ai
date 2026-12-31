import MonoVIFrameTests
noncomputable section
namespace Integral.Chart
open Mono Function Finsupp MulOpposite
universe u

variable {A L : Type u} {r : List A} (f : L → Delta r) (p q : List L)

def raw (z : Indexed r f) : Vert A :=
  (z.1.1.val ++ (expanded_returns (bigVertex f z.2).1).choose,
   PUnit.unit,expand (bigVertex f z.2).2.2 ++ z.1.2.val)

theorem rawL (z : Indexed r f) : (raw f z).1 ++ r =
    z.1.1.val ++ r ++ expand (bigVertex f z.2).1 := by
  simp only [raw,List.append_assoc,(expanded_returns _).choose_spec]

theorem raw_surj : Surjective (raw f) := by
  rintro ⟨a,⟨⟩,b⟩
  obtain ⟨l,h,s,j⟩ := initial_split r a
  obtain ⟨v,k,t,m⟩ := terminal_split r b
  obtain ⟨z,e⟩ := bigVertex_surj f (s,PUnit.unit,t)
  let i : Indexed r f := ((⟨l,h⟩,⟨v,k⟩),z)
  refine ⟨i,Prod.ext ?_ (Prod.ext rfl ?_)⟩
  · apply List.append_cancel_right (bs:=r)
    rw [rawL]
    change l ++ r ++ expand (bigVertex f z).1 = a ++ r
    rw [e]
    exact j.symm
  · change expand (bigVertex f z).2.2 ++ v = b
    rw [e]
    exact m.symm

theorem raw_pack (z : Indexed r f) (t : List L) :
    (raw f z).1 ++ full f t ++ (raw f z).2.2 =
      Mono.pack (z.1,(bigVertex f z.2).1 ++ t.map f ++ (bigVertex f z.2).2.2) := by
  unfold full
  rw [← List.append_assoc,rawL]
  simp only [raw,Mono.pack,inContext,expand_append,List.append_assoc]

theorem raw_decode (z : Indexed r f) :
    (generator (full f p) (full f q) (raw f z)).bind (decodeBlock (r:=r)) =
      represented f p q z := by
  simp only [generator,raw_pack,Lin.sub,Lin.bind,decode_pack]
  rfl

theorem rawLin (c : Lin (Indexed r f)) :
    ((c.bind (fun i => Lin.gen (raw f i))).bind
      (generator (full f p) (full f q))).bind (decodeBlock (r:=r)) = c.bind (represented f p q) := by
  induction c with
  | zero => rfl
  | gen i => exact raw_decode f p q i
  | add _ _ h k => simp only [Lin.bind,h,k]
  | neg _ h => simp only [Lin.bind,h]

theorem pair_formula (z : Indexed r f) :
    pc f p q (idx f p q z.1 z.2.1,pair p q z.2.2.1 z.2.2.2.2) =
      pair (full f p) (full f q) (raw f z).1 (raw f z).2.2 *
      pair (full f p) (full f q) r r := by
  apply Prod.ext
  · change lc f p q ((idx f p q z.1 z.2.1).1,word p q z.2.2.1) =
      name f p q (raw f z).1 * name f p q r
    rw [left_word,← word_mul,rawL]
    simp only [idx,mulL]
    simp only [inContext,List.append_nil,bigVertex]
  · change op (rc f p q ((idx f p q z.1 z.2.1).2,word p q z.2.2.2.2)) =
      op (name f p q r * name f p q (raw f z).2.2)
    rw [right_word,← word_mul]
    simp only [idx,mulR]
    simp only [inContext,List.nil_append,raw,bigVertex,List.append_assoc]

theorem vec_face (z : Indexed r f) :
    val (vec f p q) (frameFace f p q z) =
      single (idx f p q z.1 z.2.1) (val (basic p q) (face p q z.2.2)) := by
  unfold frameFace extFace
  rw [bind_val,bind_val]
  generalize face p q z.2.2 = c
  induction c with
  | zero => simp [val]
  | gen i => rfl
  | add _ _ h k => rw [val,val,h,k,single_add]
  | neg _ h => rw [val,val,h,single_neg]

end Integral.Chart
