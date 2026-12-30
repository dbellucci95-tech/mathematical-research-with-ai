import GraphPaper
open SC SC.Width
example : ∃ p, Closed p ∧ p.rank ≤ 7 ∧ (∀ G H, Emb G H → Sat G p → Sat H p) ∧
    ∀ n, 3 ≤ n → ∃ G, HasOrder G (2*n+4) ∧ SMinimal G p ∧ CW 3 true G ∧
    CW 3 false G ∧ TW 1 G ∧ ¬ CW 2 true G ∧ ¬ CW 2 false G ∧ ¬ TW 0 G := graph_main
example {C : Graph → Prop} (hc : Hered C) {p} (hp : Maintains C p) :
    (∃ q, ExistsFO q ∧ ∀ G, C G → (Sat G p ↔ Sat G q)) ↔
    ∃ b, ∀ G n, C G → SMinimal G p → HasOrder G n → n ≤ b := criterion hc hp
example : ∀ C, Hered C → (∀ b, ∃ n, 3 ≤ n ∧ b < n ∧ C (host n)) →
    ¬ ∃ q, ExistsFO q ∧ ∀ G, C G → (Sat G phi ↔ Sat G q) := no_existential
example : ¬ EP (CW 3 true) ∧ ¬ EP (CW 3 false) ∧ ¬ EP (TW 1) ∧
    ¬ EP (fun G => CW 3 true G ∧ TW 1 G) := failures
example (s : Nat → Graph) (h : ∀ i, ¬ P4 (s i).V (s i).E) :
    ∃ i j, i < j ∧ Nonempty (Emb (s i) (s j)) := p4free_wqo s h
example : (∀ k, k < 3 → ∀ lin, EP (CW k lin)) ∧ EP (TW 0) := thresholds
example {C : Graph → Prop} (hc : Hered C) (h : ∀ G, C G → ¬ P4 G.V G.E) :
    EP C := p4free_EP hc h
#print axioms SC.graph_main
#print axioms SC.Width.thresholds
#print axioms SC.criterion
example {k : Nat} {lin : Bool} {G : Graph} (h : ∃ i, G.V i) :
    CW k lin G ↔ ∃ l, StrictBuild k lin G.V l G.E := cw_normal h
example {k : Nat} {G : Graph} (e : TW k G) :
    ∃ p, (∀ i j, G.V i → G.V j → p i = p j → i = j) ∧ Effective G k p := tw_normal e
example {k : Nat} {lin : Bool} {G : Graph} :
    (∃ l, Builds k lin G.V l G.E) ↔
    ((¬ ∃ i, G.V i) ∨ ∃ x l, Produces k lin x G.V l G.E) := cw_expression_iff
example {k : Nat} {G : Graph} :
    (∃ p, (∀ i j, G.V i → G.V j → p i = p j → i = j) ∧ Merges G k p) ↔
    Contractions G k Eq := tw_partition_iff
example : Closed phi ∧ phi.rank ≤ 7 ∧ (∀ G H, Emb G H → Sat G phi → Sat H phi) ∧
    ∀ n, 3 ≤ n → HasOrder (host n) (2*n+4) ∧ SMinimal (host n) phi ∧
      (∀ lin, ExpressionWidth 3 lin (host n) ∧ ∀ k, k < 3 → ¬ ExpressionWidth k lin (host n)) ∧
      Contractions (host n) 1 Eq ∧ (∀ k, k < 1 → ¬ Contractions (host n) k Eq) := paper_main
example : (∀ k, k < 3 → ∀ lin, EP (ExpressionWidth k lin)) ∧
    EP (fun G => Contractions G 0 Eq) ∧
    ¬ EP (ExpressionWidth 3 true) ∧ ¬ EP (ExpressionWidth 3 false) ∧
    ¬ EP (fun G => Contractions G 1 Eq) ∧
    ¬ EP (fun G => ExpressionWidth 3 true G ∧ Contractions G 1 Eq) := paper_thresholds
example {G : Graph} (h : ¬ ∃ i, G.V i) :
    (∀ lin, ExpressionWidth 0 lin G) ∧ Contractions G 0 Eq := width_zero_empty h
example {G : Graph} {lin} (h : ExpressionWidth 0 lin G) : ¬ ∃ i, G.V i := no_zero_label h
example : HasOrder (host 3) 10 ∧ SMinimal (host 3) phi :=
  ⟨host_order 3,syntactic_minimal (by decide)⟩
example : Holds (host 3) ∧ P (host 3) 5 0 7 ∧ P (host 3) 5 1 7 :=
  ⟨(host_minimal (by decide)).1,Pins.hostP (by decide) (by decide),Pins.hostP (by decide) (by decide)⟩
#check SC.finite_presentation
#check SC.paper_main
#check SC.paper_thresholds
#check SC.Width.cw_expression_iff
#check SC.Width.tw_partition_iff
#print axioms SC.no_existential
#print axioms SC.failures
#print axioms SC.Width.p4free_wqo
#print axioms SC.Width.cw_normal
#print axioms SC.Width.tw_normal
#print axioms SC.Width.cw_expression_iff
#print axioms SC.Width.tw_partition_iff
#print axioms SC.paper_main
#print axioms SC.paper_thresholds
#print axioms SC.finite_presentation
#print axioms SC.Width.two_complement
#print axioms SC.Width.first_merger_twins
#print axioms SC.Width.path_four_connected
#print axioms SC.Width.path_four_no_twins
