import MonoFPSpec
namespace FPH
open LinearMap Function
universe u
variable {R A B C P Q : Type u} [Ring R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

theorem finite_prod [Module.Finite R A] [Module.Finite R B] : Module.Finite R (A × B) := by
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' R A
  obtain ⟨m,g,hg⟩ := Module.Finite.exists_fin' R B
  let L : (Fin n ⊕ Fin m → R) →ₗ[R] (Fin n → R) :=
    { toFun := fun x i => x (.inl i), map_add' := by intros; rfl, map_smul' := by intros; rfl }
  let T : (Fin n ⊕ Fin m → R) →ₗ[R] (Fin m → R) :=
    { toFun := fun x i => x (.inr i), map_add' := by intros; rfl, map_smul' := by intros; rfl }
  apply Module.Finite.of_surjective ((f.comp L).prod (g.comp T))
  rintro ⟨a,b⟩
  obtain ⟨x,rfl⟩ := hf a
  obtain ⟨y,rfl⟩ := hg b
  exact ⟨Sum.elim x y, rfl⟩

theorem finite_of_fp {n : ℕ} (h : FP R n A) : Module.Finite R A := by
  cases n with
  | zero => exact h
  | succ n =>
    rw [FP] at h
    obtain ⟨P,_,_,hp,_,f,hf,_⟩ := h
    exact Module.Finite.of_surjective f hf

theorem succ_of [Module.Projective R P] [Module.Finite R P] (p : P →ₗ[R] A)
    (hp : Surjective p) {n : ℕ} (k : FP R n (ker p)) : FP R (n+1) A := by
  rw [FP]
  exact ⟨P,inferInstance,inferInstance,inferInstance,inferInstance,p,hp,k⟩

theorem lower {n : ℕ} (h : FP R (n+1) A) : FP R n A := by
  induction n generalizing A with
  | zero => exact finite_of_fp h
  | succ n ih =>
    rw [FP] at h
    obtain ⟨P,_,_,_,_,f,hf,k⟩ := h
    exact succ_of f hf (ih k)

theorem proj_all [Module.Projective R P] [Module.Finite R P] (n : ℕ) : FP R n P := by
  induction n generalizing P with
  | zero => exact (inferInstance : Module.Finite R P)
  | succ n ih =>
    let f : P →ₗ[R] P := LinearMap.id
    have hz (x : ker f) : x = 0 := Subtype.ext (mem_ker.mp x.2)
    have hsurj : Surjective (0 : P →ₗ[R] ker f) := fun x => ⟨0,(hz x).symm⟩
    haveI : Module.Finite R (ker f) := Module.Finite.of_surjective _ hsurj
    haveI : Module.Projective R (ker f) := Module.Projective.of_split (ker f).subtype 0
      (LinearMap.ext fun x => (hz x).symm)
    exact succ_of f surjective_id (ih (P:=ker f))

theorem lift_eq [Module.Projective R P] (p : B →ₗ[R] C) (g : P →ₗ[R] C)
    (h : Surjective p) : ∃ t : P →ₗ[R] B, ∀ x, p (t x) = g x := by
  obtain ⟨t,ht⟩ := Module.projective_lifting_property p g h
  exact ⟨t,fun x => DFunLike.congr_fun ht x⟩

theorem cover_exact {i : A →ₗ[R] B} {p : B →ₗ[R] C} (h : Exact i p)
    (f : P →ₗ[R] A) (hf : Surjective f) (g : Q →ₗ[R] C) [Module.Projective R Q]
    (hg : Surjective g) : ∃ k : (P × Q) →ₗ[R] B, Surjective k ∧
      ∃ (l : ker f →ₗ[R] ker k) (t : ker k →ₗ[R] ker g), Exact l t := by
  obtain ⟨s,hs⟩ := lift_eq p g h.onto
  let k := (i.comp f).coprod s
  have he (x : P × Q) : k x = i (f x.1) + s x.2 := rfl
  have pi0 (a) : p (i a) = 0 := (h.im _).mpr ⟨a,rfl⟩
  have pk (x : P × Q) : p (k x) = g x.2 := by rw [he,map_add,pi0,hs,zero_add]
  have pre (b : B) (q : Q) (eq : p b = g q) : ∃ a : P, k (a,q) = b := by
    obtain ⟨a,ha⟩ := (h.im (b - s q)).mp (by rw [map_sub,hs,eq,sub_self])
    obtain ⟨x,rfl⟩ := hf a
    exact ⟨x,by rw [he]; change i (f x) + s q = b; rw [ha,sub_add_cancel]⟩
  refine ⟨k,?_,?_⟩
  · intro b
    obtain ⟨q,hq⟩ := hg (p b)
    obtain ⟨x,hx⟩ := pre b q hq.symm
    exact ⟨(x,q),hx⟩
  let l := LinearMap.codRestrict (ker k) ((ker f).subtype.prod (0 : ker f →ₗ[R] Q))
    (fun x => by
      change k (x.val,0) = 0
      change i (f x.val) + s 0 = 0
      rw [mem_ker.mp x.property,map_zero,map_zero,zero_add])
  let t := LinearMap.codRestrict (ker g) ((snd R P Q).comp (ker k).subtype)
    (fun x => by change g x.val.2 = 0; rw [← pk,mem_ker.mp x.property,map_zero])
  refine ⟨l,t,?_,?_,?_⟩
  · exact fun x y e => Subtype.ext (congrArg (fun z : ker k => z.val.1) e)
  · intro q
    obtain ⟨x,hx⟩ := pre 0 q.val (by rw [map_zero,mem_ker.mp q.property])
    exact ⟨⟨(x,q.val),hx⟩,rfl⟩
  · intro x
    constructor
    · intro hx
      have z : x.val.2 = 0 := congrArg Subtype.val hx
      have e := mem_ker.mp x.property
      rw [he,z,map_zero,add_zero] at e
      exact ⟨⟨x.val.1,h.inj (e.trans (map_zero i).symm)⟩,Subtype.ext (Prod.ext rfl z.symm)⟩
    · rintro ⟨y,rfl⟩
      rfl

theorem extension {i : A →ₗ[R] B} {p : B →ₗ[R] C} (h : Exact i p) (n : ℕ)
    (a : FP R n A) (c : FP R n C) : FP R n B := by
  induction n generalizing A B C with
  | zero =>
    haveI := finite_of_fp a
    haveI := finite_of_fp c
    obtain ⟨m,f,hf⟩ := Module.Finite.exists_fin' R A
    obtain ⟨l,g,hg⟩ := Module.Finite.exists_fin' R C
    obtain ⟨k,hk,_⟩ := cover_exact h f hf g hg
    haveI := finite_prod (R:=R) (A:=Fin m → R) (B:=Fin l → R)
    exact Module.Finite.of_surjective k hk
  | succ n ih =>
    rw [FP] at a c
    obtain ⟨P,_,_,_,_,f,hf,kf⟩ := a
    obtain ⟨Q,_,_,_,_,g,hg,kg⟩ := c
    obtain ⟨k,hk,l,t,ex⟩ := cover_exact h f hf g hg
    haveI := finite_prod (R:=R) (A:=P) (B:=Q)
    exact succ_of k hk (ih ex kf kg)

theorem horseshoe (R : Type u) [Ring R] : Horseshoe R := by
  intro L M N _ _ _ _ _ _ i p h n a c
  exact extension h n a c

theorem prod_fp {n : ℕ} (a : FP R n A) (b : FP R n B) : FP R n (A × B) := by
  apply extension (i := inl R A B) (p := snd R A B) _ n a b
  refine ⟨fun _ _ h => congrArg Prod.fst h,fun b => ⟨(0,b),rfl⟩,?_⟩
  rintro ⟨x,y⟩
  exact ⟨fun h => ⟨x,Prod.ext rfl (Eq.symm h)⟩, fun ⟨a,h⟩ => congrArg Prod.snd h.symm⟩

theorem retract_kernel (i : A →ₗ[R] B) (p : B →ₗ[R] A) (pi : ∀ a, p (i a) = a)
    [Module.Projective R P] [Module.Projective R Q] (f : P →ₗ[R] A) (hf : Surjective f)
    (g : Q →ₗ[R] B) (hg : Surjective g) :
    ∃ (l : ker f →ₗ[R] ker g × P) (r : ker g × P →ₗ[R] ker f), ∀ z, r (l z) = z := by
  obtain ⟨s,hs⟩ := lift_eq g (i.comp f) hg
  obtain ⟨t,ht⟩ := lift_eq f (p.comp g) hf
  let m := LinearMap.codRestrict (ker g) (s.comp (ker f).subtype)
    (fun z => by change g (s z.val) = 0; rw [hs,LinearMap.comp_apply,mem_ker.mp z.property,map_zero])
  let l := m.prod (ker f).subtype
  let r := LinearMap.codRestrict (ker f)
    ((t.comp (ker g).subtype).coprod (LinearMap.id - t.comp s))
    (fun z => by
      change f (t z.1.val + (z.2 - t (s z.2))) = 0
      rw [map_add,map_sub,ht,ht,LinearMap.comp_apply,LinearMap.comp_apply,mem_ker.mp z.1.property,
        map_zero,hs,LinearMap.comp_apply,pi,sub_self,zero_add])
  refine ⟨l,r,fun z => Subtype.ext ?_⟩
  change t (s z.val) + (z.val - t (s z.val)) = z.val
  rw [add_comm,sub_add_cancel]

theorem retract_fp (i : A →ₗ[R] B) (p : B →ₗ[R] A) (pi : ∀ a, p (i a) = a)
    {n : ℕ} (h : FP R n B) : FP R n A := by
  induction n generalizing A B with
  | zero =>
    haveI := finite_of_fp h
    exact Module.Finite.of_surjective p (fun a => ⟨i a,pi a⟩)
  | succ n ih =>
    haveI := finite_of_fp h
    haveI := Module.Finite.of_surjective p (fun a => ⟨i a,pi a⟩)
    obtain ⟨m,f,hf⟩ := Module.Finite.exists_fin' R A
    rw [FP] at h
    obtain ⟨Q,_,_,_,_,g,hg,k⟩ := h
    obtain ⟨l,r,e⟩ := retract_kernel i p pi f hf g hg
    exact succ_of f hf (ih l r e (prod_fp k (proj_all n)))

theorem shift [Module.Finite R P] [Module.Projective R P] (p : P →ₗ[R] A)
    (hp : Surjective p) (n : ℕ) : FP R (n+1) A ↔ FP R n (ker p) := by
  refine ⟨?_, succ_of p hp⟩
  intro h
  rw [FP] at h
  obtain ⟨Q,_,_,_,_,g,hg,k⟩ := h
  obtain ⟨l,r,e⟩ := retract_kernel LinearMap.id LinearMap.id (fun _ => rfl) p hp g hg
  exact retract_fp l r e (prod_fp k (proj_all n))

theorem degree_shift (R : Type u) [Ring R] : DegreeShift R := by
  intro P M _ _ _ _ _ _ p hp n
  exact shift p hp n
