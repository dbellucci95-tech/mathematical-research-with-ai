import GraphPaper.Clique
import GraphPaper.Twin
import GraphPaper.Co
import GraphPaper.Family
import GraphPaper.Witness
namespace SC
open Width
theorem widths : WidthSpec := by
  intro n hn
  have nc : ¬ Co (host n).V (host n).E := fun h => h.free (host_path hn)
  exact ⟨host_cw hn,host_cw hn,host_tw hn,
    fun ⟨_,h⟩ => nc (co_cw h (by decide)).1,fun ⟨_,h⟩ => nc (co_cw h (by decide)).1,
    fun h => nc (tw_zero h)⟩

theorem graph_main : ∃ p, Closed p ∧ p.rank ≤ 7 ∧ Global p ∧
    ∀ n, 3 ≤ n → ∃ G, HasOrder G (2*n+4) ∧ SMinimal G p ∧ CW 3 true G ∧
      CW 3 false G ∧ TW 1 G ∧ ¬ CW 2 true G ∧ ¬ CW 2 false G ∧ ¬ TW 0 G :=
  ⟨phi,logic.1,logic.2.1,global_phi,fun n h => ⟨host n,host_order n,syntactic_minimal h,widths n h⟩⟩
theorem no_existential : Negative := by
  intro C hc sub he
  obtain ⟨b,hb⟩ := bounded_of_ex hc he
  obtain ⟨n,hn,bl,c⟩ := sub b
  have high := hb _ _ c (syntactic_minimal hn) (host_order n)
  omega

theorem fails (C : Graph → Prop) (h : Hered C) (a : ∀ n, 3 ≤ n → C (host n)) : ¬ EP C := by
  intro p
  apply no_existential C h _ (p phi logic.1 (fun G H _ _ => global_phi G H))
  intro b
  exact ⟨b+3,by omega,by omega,a _ (by omega)⟩

theorem failures : ¬ EP (CW 3 true) ∧ ¬ EP (CW 3 false) ∧ ¬ EP (TW 1) ∧
    ¬ EP (fun G => CW 3 true G ∧ TW 1 G) :=
  ⟨fails _ (hered_cw _ _) (fun _ => host_cw),fails _ (hered_cw _ _) (fun _ => host_cw),
   fails _ (hered_tw _) (fun _ => host_tw),
   fails _ (fun h f => ⟨hered_cw _ _ h.1 f,hered_tw _ h.2 f⟩)
     (fun _ hn => ⟨host_cw hn,host_tw hn⟩)⟩
end SC
