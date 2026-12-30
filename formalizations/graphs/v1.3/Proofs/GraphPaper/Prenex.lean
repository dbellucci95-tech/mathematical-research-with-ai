import GraphPaper.Logic
namespace SC
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
open F

theorem prenex_iff (G : Graph) : Sat G prenex ↔ Sat G phi := by
  classical
  rw [semPhi]
  unfold Sat prenex
  rw [show List.range 21 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] by decide]
  simp (config := {decide := true}) only [exs,alls,List.foldr_cons,List.foldr_nil,
    matrix,squareF,clawF,mark,diffF,hit,neq,F.eval,put,↓reduceIte]
  constructor
  · rintro ⟨s,hs,a,ha,t,ht,r,hr,b,hb,z,hz,i,hi,j,hj,k,hk,y,hy,u,hu,v,hv,m,hm,
      n,hn,l,hl,p,hp,q,hq,c,hc,d,hd,x,hx,w,hw,h⟩
    obtain ⟨_,_,_,_,⟨sa,st,at',sq,ts,ta,cl⟩,_⟩ := h s hs s hs s hs
    refine ⟨s,a,t,⟨hs,ha,ht,sa,st,at',⟨r,b,z,hr,hb,hz,sq⟩,ts,ta,⟨i,j,k,hi,hj,hk,cl⟩⟩,?_⟩
    rintro ⟨h₁,h₂,h₃⟩
    have reduce (e f g : Nat) (he : G.V e) (hf : G.V f) (hg : G.V g) :
        ∃ o, G.V o ∧ ∃ z, G.V z ∧ Raw G s a s x w ∧
        (e ≠ t → Raw G s a f e g → Raw G s a e o z) := by
      obtain ⟨o,ho,z,hz,_,dis⟩ := h e he f hf g hg
      refine ⟨o,ho,z,hz,?_⟩
      rcases dis with bad|bad|bad|good
      · exact False.elim (h₁ y ⟨hy,bad.1⟩ bad.2)
      · rcases bad with ⟨nu,nv,mm,nn,uv,dm,dn,ne⟩
        exact False.elim (ne (h₂ u v m n ⟨hu,fun j => nu j.2⟩ ⟨hv,fun j => nv j.2⟩
            ⟨hm,mm⟩ ⟨hn,nn⟩ uv dm dn))
      · exact False.elim (bad.2.2 (h₃ l p q ⟨c,mkD hc hp hl bad.1⟩ ⟨d,mkD hd hq hl bad.2.1⟩))
      · exact good
    obtain ⟨_,_,_,_,hxw,_⟩ := reduce s s s hs hs hs
    refine ⟨⟨x,w,mkD hs hx hw hxw⟩,?_⟩
    rintro e ne ⟨f,g,fg⟩
    obtain ⟨o,ho,z,hz,_,imp⟩ := reduce e f g fg.2.1.1 fg.1.1 fg.2.2.1.1
    exact ⟨o,z,mkD fg.2.1.1 ho hz (imp ne (rawD fg))⟩
  · rintro ⟨s,a,t,⟨hs,ha,ht,sa,st,at',⟨r,b,z,hr,hb,hz,sq⟩,ts,ta,⟨i,j,k,hi,hj,hk,cl⟩⟩,imp⟩
    refine ⟨s,hs,a,ha,t,ht,r,hr,b,hb,z,hz,i,hi,j,hj,k,hk,?_⟩
    apply Classical.byContradiction
    intro no
    have ax : A G s a t := by
      refine ⟨?_,?_,?_⟩
      · intro y hy ty
        apply no
        refine ⟨y,hy.1,s,hs,s,hs,s,hs,s,hs,s,hs,s,hs,s,hs,s,hs,s,hs,s,hs,s,hs,?_⟩
        intro _ _ _ _ _ _
        exact ⟨s,hs,s,hs,⟨sa,st,at',sq,ts,ta,cl⟩,.inl ⟨hy.2,ty⟩⟩
      · intro u v m n hu hv hm hn uv dm dn
        apply Classical.byContradiction
        intro ne
        apply no
        refine ⟨s,hs,u,hu.1,v,hv.1,m,hm.1,n,hn.1,s,hs,s,hs,s,hs,s,hs,s,hs,s,hs,s,hs,?_⟩
        intro _ _ _ _ _ _
        exact ⟨s,hs,s,hs,⟨sa,st,at',sq,ts,ta,cl⟩,.inr (.inl
          ⟨fun h => hu.2 ⟨hu.1,h⟩,fun h => hv.2 ⟨hv.1,h⟩,hm.2,hn.2,uv,dm,dn,ne⟩)⟩
      · rintro l p q ⟨c,cp⟩ ⟨d,dq⟩
        apply Classical.byContradiction
        intro ne
        apply no
        refine ⟨s,hs,s,hs,s,hs,s,hs,s,hs,l,cp.2.2.1.1,p,cp.2.1.1,q,dq.2.1.1,c,cp.1.1,d,dq.1.1,s,hs,s,hs,?_⟩
        intro _ _ _ _ _ _
        exact ⟨s,hs,s,hs,⟨sa,st,at',sq,ts,ta,cl⟩,.inr (.inr (.inl ⟨rawD cp,rawD dq,ne⟩))⟩
    obtain ⟨⟨x,w,xw⟩,forward⟩ := imp ax
    apply no
    refine ⟨s,hs,s,hs,s,hs,s,hs,s,hs,s,hs,s,hs,s,hs,s,hs,s,hs,x,xw.2.1.1,w,xw.2.2.1.1,?_⟩
    intro e he f hf g hg
    by_cases h : e ≠ t ∧ Raw G s a f e g
    · obtain ⟨o,z',d⟩ := forward e h.1 ⟨f,g,mkD hf he hg h.2⟩
      exact ⟨o,d.2.1.1,z',d.2.2.1.1,⟨sa,st,at',sq,ts,ta,cl⟩,
        .inr (.inr (.inr ⟨rawD xw,fun _ _ => rawD d⟩))⟩
    · exact ⟨s,hs,s,hs,⟨sa,st,at',sq,ts,ta,cl⟩,
        .inr (.inr (.inr ⟨rawD xw,fun l r => False.elim (h ⟨l,r⟩)⟩))⟩
theorem prenex_spec : PrenexSpec := ⟨blocks,prenex_iff⟩
end SC
