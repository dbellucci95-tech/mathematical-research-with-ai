import GraphPaper.Path
namespace SC
open F
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {G : Graph} {e : Env}
theorem small : pF.rank ≤ 3 ∧ aF.rank ≤ 4 ∧ bF.rank ≤ 3 ∧ Closed phi ∧ phi.rank ≤ 7 := by
  unfold Closed
  decide +kernel
theorem blocks : Three prenex := by
  refine ⟨?_,List.range 21,[21,22,23],[24,25],matrix,?_,rfl⟩
  · unfold Closed; decide +kernel
  · decide +kernel

theorem semP (hs : G.V (e 0)) (ha : G.V (e 1)) (ht : G.V (e 2)) :
    pF.eval G e ↔ P G (e 0) (e 1) (e 2) := by
  simp [pF, exs, squareF, clawF, neq, F.eval, put, P, hs, ha, ht, and_assoc,
    ← exists_and_left]
def Raw (G : Graph) (s a u v y : Nat) :=
  ¬ (G.E s u ∧ G.E a u) ∧ ¬ (G.E s v ∧ G.E a v) ∧ (G.E s y ∧ G.E a y) ∧
  G.E u v ∧ G.E u y ∧ ¬G.E v y
variable {s a u v y : Nat}
theorem mkD (hu : G.V u) (hv : G.V v) (hy : G.V y) (r : Raw G s a u v y) :
    D G s a u v y :=
  ⟨⟨hu,fun q => r.1 q.2⟩,⟨hv,fun q => r.2.1 q.2⟩,⟨hy,r.2.2.1⟩,r.2.2.2⟩
theorem rawD (d : D G s a u v y) : Raw G s a u v y :=
  ⟨fun q => d.1.2 ⟨d.1.1,q⟩,fun q => d.2.1.2 ⟨d.2.1.1,q⟩,d.2.2.1.2,d.2.2.2⟩

theorem semA (G : Graph) (e : Env) : aF.eval G e ↔ A G (e 0) (e 1) (e 2) := by
  simp only [aF,alls,diffF,hit,mark,neq,List.foldr_cons,List.foldr_nil,F.eval,put]
  simp only [if_neg (by decide : (0:Nat) ≠ 9)]
  simp (config := {decide := true}) only [↓reduceIte]
  constructor
  · rintro ⟨i,j,k⟩
    refine ⟨fun y h => i y h.1 h.2,?_,?_⟩
    · intro u v y z hu hv hy hz uv dy dz
      exact Classical.byContradiction fun ne => j u hu.1 v hv.1 y hy.1 z hz.1
        ⟨fun p => hu.2 ⟨hu.1,p⟩,fun p => hv.2 ⟨hv.1,p⟩,hy.2,hz.2,uv,dy,dz,ne⟩
    · rintro y v w ⟨u,d⟩ ⟨z,f⟩
      exact k y d.2.2.1.1 v d.2.1.1 w f.2.1.1 ⟨u,d.1.1,rawD d⟩ ⟨z,f.1.1,rawD f⟩
  · rintro ⟨i,j,k⟩
    refine ⟨fun y h q => i y ⟨h,q⟩,?_,?_⟩
    · rintro u hu v hv y hy z hz ⟨a,b,c,d,e',f,g,n⟩
      exact n (j u v y z ⟨hu,fun q => a q.2⟩ ⟨hv,fun q => b q.2⟩ ⟨hy,c⟩ ⟨hz,d⟩ e' f g)
    · rintro y hy v hv w hw ⟨u,hu,d⟩ ⟨z,hz,f⟩
      exact k y v w ⟨u,mkD hu hv hy d⟩ ⟨z,mkD hz hw hy f⟩

theorem semB (hs : G.V (e 0)) : bF.eval G e ↔ B G (e 0) (e 1) (e 2) := by
  simp (config := {decide := true}) only [bF,exs,hit,mark,neq,List.foldr_cons,List.foldr_nil,F.eval,put,↓reduceIte]
  constructor
  · rintro ⟨⟨v,hv,m,hm,r⟩,c⟩
    refine ⟨⟨_,_,mkD hs hv hm r⟩,?_⟩
    rintro v ne ⟨i,m,d⟩
    obtain ⟨j,hj,z,hz,t⟩ := c v d.2.1.1 ne ⟨i,d.1.1,m,d.2.2.1.1,rawD d⟩
    exact ⟨_,_,mkD d.2.1.1 hj hz t⟩
  · rintro ⟨⟨v,m,d⟩,c⟩
    refine ⟨⟨_,d.2.1.1,_,d.2.2.1.1,rawD d⟩,?_⟩
    rintro v hv ne ⟨i,hi,m,hm,r⟩
    obtain ⟨j,z,t⟩ := c v ne ⟨i,m,mkD hi hv hm r⟩
    exact ⟨_,t.2.1.1,_,t.2.2.1.1,rawD t⟩

theorem semPhi (G : Graph) : Sat G phi ↔ Holds G := by
  simp only [Sat,phi,exs,List.foldr_cons,List.foldr_nil,F.eval]
  constructor
  · rintro ⟨s,hs,a,ha,t,ht,p,i⟩
    let r := put (put (put (fun _ => 0) 0 s) 1 a) 2 t
    exact ⟨s,a,t,(semP (e:=r) hs ha ht).mp p,
      fun h => (semB (e:=r) hs).mp (i ((semA G r).mpr h))⟩
  · rintro ⟨s,a,t,p,i⟩
    let r := put (put (put (fun _ => 0) 0 s) 1 a) 2 t
    exact ⟨s,p.1,a,p.2.1,t,p.2.2.1,(semP (e:=r) p.1 p.2.1 p.2.2.1).mpr p,
      fun h => (semB (e:=r) p.1).mpr (i ((semA G r).mp h))⟩
theorem logic : LogicSpec := ⟨small.2.2.2.1,small.2.2.2.2,semPhi⟩
theorem global_phi : Global phi := fun G H e h =>
  (semPhi H).mpr (preservation G H e ((semPhi G).mp h))
end SC
