/-
  A coordinate comparison lemma for arbitrary chain-level binary operations.
  No associativity, choice of unit in positive degree, or higher operations are used.
-/
module
public import P032TaylorCore
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace P032Taylor
variable {R k : Type} [CommRing R] [Field k] {x y z : R}

def d₁ (x y z : R) : Three R →ₗ[R] R where
  toFun := D₁ x y z
  map_add' a b := by
    simp only [D₁, Prod.fst_add, Prod.snd_add]
    ring1
  map_smul' t a := by
    simp only [D₁, Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]
    ring1

def d₂ (x y z : R) : Three R →ₗ[R] Three R where
  toFun := D₂ x y z
  map_add' a b := by
    apply Prod.ext
    · simp only [D₂,Prod.fst_add,Prod.snd_add]; ring1
    apply Prod.ext <;> simp only [D₂,Prod.fst_add,Prod.snd_add] <;> ring1
  map_smul' t a := by
    apply Prod.ext
    · simp only [D₂,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]; ring1
    apply Prod.ext <;>
      simp only [D₂,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply] <;> ring1

def d₃ (x y z : R) : R →ₗ[R] Three R where
  toFun := D₃ x y z
  map_add' a b := by
    apply Prod.ext
    · simp only [D₃,Prod.fst_add]; ring1
    apply Prod.ext <;> simp only [D₃,Prod.fst_add,Prod.snd_add] <;> ring1
  map_smul' t a := by
    apply Prod.ext
    · simp only [D₃,Prod.smul_fst,smul_eq_mul,RingHom.id_apply]; ring1
    apply Prod.ext <;>
      simp only [D₃,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply] <;> ring1

def taylorRight (x y : R) (a : Three R) : Three R →ₗ[R] Three R where
  toFun := mul₁₁ x y a
  map_add' b c := by
    apply Prod.ext
    · simp only [mul₁₁,Prod.fst_add,Prod.snd_add]; ring1
    apply Prod.ext <;> simp only [mul₁₁,Prod.fst_add,Prod.snd_add] <;> ring1
  map_smul' t b := by
    apply Prod.ext
    · simp only [mul₁₁,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]; ring1
    apply Prod.ext <;>
      simp only [mul₁₁,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply] <;> ring1

theorem expand_three (a : Three R) :
    a = a.1 • e₁ R + a.2.1 • e₂ R + a.2.2 • e₃ R := by
  simp [e₁,e₂,e₃,Prod.smul_mk,Prod.mk_add_mk]

section Free
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Lifting just the three basis vectors suffices. -/
theorem lift_three (F : Three R →ₗ[R] M) (d : N →ₗ[R] M)
    (h : ∀ a, ∃ t, d t=F a) :
    ∃ G : Three R →ₗ[R] N, ∀ a, d (G a) = F a := by
  obtain ⟨u,hu⟩ := h (e₁ R)
  obtain ⟨v,hv⟩ := h (e₂ R)
  obtain ⟨w,hw⟩ := h (e₃ R)
  let G : Three R →ₗ[R] N := {
    toFun := fun a => a.1 • u + a.2.1 • v + a.2.2 • w
    map_add' := by
      intro a b
      simp only [Prod.fst_add,Prod.snd_add,add_smul]
      abel
    map_smul' := by
      intro c a
      simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_add,smul_assoc] }
  refine ⟨G,fun a => ?_⟩
  change d (a.1 • u + a.2.1 • v + a.2.2 • w) = F a
  rw [map_add,map_add,map_smul,map_smul,map_smul,hu,hv,hw,← map_smul,← map_smul,
    ← map_smul,← map_add,← map_add,← expand_three a]

end Free

theorem red_add (π : R →+* k) (a b : Three R) :
    reduce π (a+b)=reduce π a+reduce π b := by
  simp [reduce,Prod.mk_add_mk]

theorem red_sub (π : R →+* k) (a b : Three R) :
    reduce π (a-b)=reduce π a-reduce π b := by
  simp [reduce,Prod.mk_sub_mk]

theorem red_smul (π : R →+* k) (c : R) (a : Three R) :
    reduce π (c • a)=π c • reduce π a := by
  simp [reduce,Prod.smul_mk]

theorem row_of_zero (π : R →+* k) (l : Three R →ₗ[R] R) (a : Three R)
    (h : reduce π a=0) : π (l a)=0 := by
  have h₁ : π a.1 = 0 := congrArg (fun v : Three k => v.1) h
  have h₂ : π a.2.1 = 0 := congrArg (fun v : Three k => v.2.1) h
  have h₃ : π a.2.2 = 0 := congrArg (fun v : Three k => v.2.2) h
  rw [expand_three a,map_add l,map_add l,map_smul l,map_smul l,map_smul l]
  simp [h₁,h₂,h₃]

/-- Identities forced by the arity-two chain rule.
p is the scalar m₂(1,1). L and J allow multiplication by the degree-zero
generator to act on either side by any chain maps lifting p. Only one
ordered mixed product is needed, since we can reverse the inputs. -/
structure Pairing (x y z : R) where
  p : R
  L : Three R →ₗ[R] Three R
  J : Three R →ₗ[R] Three R
  L₂ : Three R → Three R
  B : Three R →ₗ[R] Three R →ₗ[R] Three R
  C : Three R → Three R → R
  left₁ : ∀ a, d₁ x y z (L a)=p*d₁ x y z a
  right₁ : ∀ a, d₁ x y z (J a)=p*d₁ x y z a
  left₂ : ∀ a, d₂ x y z (L₂ a)=L (d₂ x y z a)
  rule₁₁ : ∀ a b, d₂ x y z (B a b)=
    d₁ x y z a • L b - d₁ x y z b • J a
  rule₁₂ : ∀ a v, d₃ x y z (C a v)=
    d₁ x y z a • L₂ v - B a (d₂ x y z v)

variable [IsDomain R]

theorem homotopy₁ (h : Regular x y z) (p : R) (L : Three R →ₗ[R] Three R)
    (u : ∀ a, d₁ x y z (L a) = p*d₁ x y z a) :
    ∃ T : Three R →ₗ[R] Three R, ∀ a, d₂ x y z (T a) = L a - p • a := by
  refine lift_three (L - p • (LinearMap.id : Three R →ₗ[R] Three R)) (d₂ x y z) ?_
  intro a
  apply (exact₁ h _).mp
  change d₁ x y z (L a - p • a)=0
  rw [map_sub,map_smul,u,smul_eq_mul,sub_self]

theorem homotopy₂ (h : Regular x y z) (m : Pairing x y z) (T : Three R →ₗ[R] Three R)
    (ht : ∀ a, d₂ x y z (T a) = m.L a - m.p • a) (v : Three R) :
    ∃ t, d₃ x y z t = m.L₂ v - m.p • v - T (d₂ x y z v) := by
  apply (exact₂ h _).mp
  change d₂ x y z (m.L₂ v - m.p • v - T (d₂ x y z v)) = 0
  rw [map_sub,map_sub,map_smul,ht,m.left₂,sub_self]

theorem homotopy₁₁ (h : Regular x y z) (m : Pairing x y z)
    (T U : Three R →ₗ[R] Three R)
    (ht : ∀ a, d₂ x y z (T a) = m.L a - m.p • a)
    (hu : ∀ a, d₂ x y z (U a) = m.J a - m.p • a) (a : Three R) :
    ∃ H : Three R →ₗ[R] R, ∀ b, d₃ x y z (H b) =
      m.B a b - m.p • mul₁₁ x y a b - d₁ x y z a • T b + d₁ x y z b • U a := by
  let f := m.B a - m.p • taylorRight x y a - d₁ x y z a • T +
    (d₁ x y z).smulRight (U a)
  apply lift_three f (d₃ x y z)
  intro b
  apply (exact₂ h _).mp
  change d₂ x y z (m.B a b - m.p • mul₁₁ x y a b - d₁ x y z a • T b +
    d₁ x y z b • U a) = 0
  have hb : d₂ x y z (mul₁₁ x y a b) = d₁ x y z a • b - d₁ x y z b • a :=
    leibniz₁₁ x y z a b
  rw [map_add,map_sub,map_sub,map_smul,map_smul,map_smul,m.rule₁₁,ht,hu,hb,
    smul_sub,smul_sub,smul_sub,smul_comm m.p (d₁ x y z a),smul_comm m.p (d₁ x y z b)]
  abel

theorem homotopy₁₂ (h : Regular x y z) (m : Pairing x y z)
    (T U : Three R →ₗ[R] Three R) (a v : Three R)
    (H : Three R →ₗ[R] R)
    (ht : ∀ b, d₃ x y z (H b) =
      m.B a b - m.p • mul₁₁ x y a b - d₁ x y z a • T b + d₁ x y z b • U a)
    {t : R} (he : d₃ x y z t = m.L₂ v - m.p • v - T (d₂ x y z v)) :
    m.C a v - m.p*mul₁₂ x y a v = d₁ x y z a *t - H (d₂ x y z v) := by
  apply exact₃ h
  change d₃ x y z (m.C a v - m.p • mul₁₂ x y a v) =
    d₃ x y z (d₁ x y z a • t - H (d₂ x y z v))
  have hb : d₃ x y z (mul₁₂ x y a v) =
      d₁ x y z a • v - mul₁₁ x y a (d₂ x y z v) := leibniz₁₂ x y z a v
  have hd : d₁ x y z (d₂ x y z v)=0 := D₁_D₂ x y z v
  rw [map_sub,map_sub,map_smul,map_smul,m.rule₁₂,hb,he,ht,hd,zero_smul,
    smul_sub,smul_sub,smul_sub,smul_comm m.p (d₁ x y z a)]
  abel

theorem all_pairings (h : Regular x y z) (m : Pairing x y z)
    (π : R →+* k) (hx : π x=0) (hy : π y=0) (hz : π z=0)
    (hp : π m.p=1) :
    (∀ a b, reduce π (m.B a b) = reduce π (mul₁₁ x y a b)) ∧
    (∀ a v, π (m.C a v)=0) := by
  obtain ⟨T,ht⟩ := homotopy₁ h m.p m.L m.left₁
  obtain ⟨U,hu⟩ := homotopy₁ h m.p m.J m.right₁
  obtain ⟨min₁,min₂,min₃⟩ := minimal π x y z hx hy hz
  constructor
  · intro a b
    obtain ⟨H,hH⟩ := homotopy₁₁ h m T U ht hu a
    have he := congrArg (reduce π) (hH b)
    have ht₃ : reduce π (d₃ x y z (H b)) = 0 := min₃ _
    have ha : π (d₁ x y z a)=0 := min₁ a
    have hb : π (d₁ x y z b)=0 := min₁ b
    rw [ht₃,red_add,red_sub,red_sub,red_smul,red_smul,red_smul,hp,ha,hb,
      one_smul,zero_smul,zero_smul,sub_zero,add_zero] at he
    exact sub_eq_zero.mp he.symm
  · intro a v
    obtain ⟨H,hH⟩ := homotopy₁₁ h m T U ht hu a
    obtain ⟨t,he⟩ := homotopy₂ h m T ht v
    have eq := congrArg π (homotopy₁₂ h m T U a v H hH he)
    have ha : π (d₁ x y z a)=0 := min₁ a
    have hv : π (H (d₂ x y z v))=0 := row_of_zero π H _ (min₂ v)
    rw [map_sub,map_sub,map_mul,map_mul,ha,hv,fibre₁₂ π x y hx hy,
        mul_zero,zero_mul,sub_zero,sub_zero] at eq
    exact eq


section Lifts
variable {R k : Type} [CommRing R] [Field k] {x y z : R}

/-- Congruence under all linear changes, with no multigrading assumption. -/
theorem red_congr (π : R →+* k) (L : Three R →ₗ[R] Three R) {a b : Three R}
    (e : reduce π a = reduce π b) : reduce π (L a) = reduce π (L b) := by
  have hz : reduce π (a-b)=0 := by rw [red_sub,e,sub_self]
  have h (l : Three R →ₗ[R] R) : π (l (L a)) = π (l (L b)) := by
    apply sub_eq_zero.mp
    rw [← map_sub,← map_sub,← map_sub]
    exact row_of_zero π (l.comp L) _ hz
  apply Prod.ext
  · exact h (LinearMap.fst R R (R × R))
  apply Prod.ext
  · exact h ((LinearMap.fst R R R).comp (LinearMap.snd R R (R × R)))
  · exact h ((LinearMap.snd R R R).comp (LinearMap.snd R R (R × R)))

/-- Two ordered products may be specified independently. In applications
the second comes from the graded opposite of the first. The target of
each projection can be written in arbitrary bases via a chain isomorphism. -/
structure SplitData (π : R →+* k) (x y z : R) where
  left : Pairing x y z
  right : Pairing x y z
  unitL : π left.p=1
  unitR : π right.p=1
  P : Three R →ₗ[R] Three R
  Q : R →ₗ[R] R
  weight₂ : ∀ a b, reduce π (P (left.B a b))=0
  weight₃ : ∀ t, π (t-Q t) ∈ Submodule.span k
    (Set.range (fun s : Three R × Three R => π (left.C s.1 s.2)) ∪
     Set.range (fun s : Three R × Three R => π (right.C s.1 s.2)))
  differential : ∀ t, P (D₃ x y z (Q t))=D₃ x y z (Q t)

/-- A fortiori there is no split system with the actual binary chain products
and the length-one projections of a quadratic presentation in these coordinates. -/
theorem no_split_data [IsDomain R] (h : Regular x y z) (π : R →+* k)
    (hx : π x=0) (hy : π y=0) (hz : π z=0) :
    ¬ Nonempty (SplitData π x y z) := by
  rintro ⟨s⟩
  obtain ⟨eq,hl⟩ := all_pairings h s.left π hx hy hz s.unitL
  have hr := (all_pairings h s.right π hx hy hz s.unitR).2
  apply no_unary_lifts h π hx hy
  refine ⟨⟨s.P,s.Q,?_,?_,s.differential⟩⟩
  · intro u v
    exact (red_congr π s.P (eq u v)).symm.trans (s.weight₂ u v)
  · intro t
    refine Submodule.span_le.mpr ?_ (s.weight₃ t)
    rintro _ (⟨p,rfl⟩|⟨p,rfl⟩)
    · change π (s.left.C p.1 p.2) ∈ products₃ π x y
      rw [hl]
      exact Submodule.zero_mem _
    · change π (s.right.C p.1 p.2) ∈ products₃ π x y
      rw [hr]
      exact Submodule.zero_mem _

end Lifts

/-- Over this regular sequence every scalar row killing the top column
has zero reduction on the entire free module. No choice of product is used. -/
theorem syzygy_row_zero (h : Regular x y z) (π : R →+* k)
    (hx : π x = 0) (hy : π y = 0) (hz : π z = 0)
    (l : Three R →ₗ[R] R) (kill : l (D₃ x y z 1) = 0) (v : Three R) :
    π (l v) = 0 := by
  rw [top_expansion,map_add,map_add,map_smul,map_smul,map_smul] at kill
  simp only [smul_eq_mul,mul_one,neg_mul] at kill
  let r := l (e₁ R)
  let s := l (e₂ R)
  let w := l (e₃ R)
  change z*r + -(y*s) + x*w = 0 at kill
  obtain ⟨a,b,hr⟩ := h.modXY (-w) s r (by
    calc z*r = (z*r + -(y*s) + x*w) + (x*(-w) + y*s) := by ring1
         _ = _ := by rw [kill,zero_add])
  have e : x*(z*a+w) + y*(z*b-s) = 0 := by
    rw [hr] at kill
    calc x*(z*a+w) + y*(z*b-s) = z*(x*a+y*b) + -(y*s) + x*w := by ring1
         _ = 0 := kill
  obtain ⟨t,ht,hu⟩ := syzygy h e
  have hw : w = -(y*t)-z*a := by rw [← ht]; ring1
  have hs : s = z*b-x*t := by rw [← hu]; ring1
  have h₁ : π (l (e₁ R)) = 0 := by change π r = 0; rw [hr]; simp [hx,hy]
  have h₂ : π (l (e₂ R)) = 0 := by change π s = 0; rw [hs]; simp [hx,hz]
  have h₃ : π (l (e₃ R)) = 0 := by change π w = 0; rw [hw]; simp [hy,hz]
  rw [expand_three v,map_add l,map_add l,map_smul l,map_smul l,map_smul l]
  simp [h₁,h₂,h₃]

/-- Even after any change of module coordinates, no surjective functional
kills a nonzero scalar multiple of the column. In particular, the image cannot
lie in a direct summand with a free complement of rank one. -/
theorem no_hyperplane (h : Regular x y z) (π : R →+* k)
    (hx : π x = 0) (hy : π y = 0) (hz : π z = 0)
    {M : Type} [AddCommGroup M] [Module R M]
    (e : Three R ≃ₗ[R] M) (q : M →ₗ[R] R) (hq : Function.Surjective q)
    {t : R} (ht : t ≠ 0) :
    q (e (D₃ x y z t)) ≠ 0 := by
  intro kill
  have eq : D₃ x y z t =
      t • D₃ x y z 1 := by
    simp [D₃,Prod.smul_mk,mul_comm]
  rw [eq,map_smul,map_smul,smul_eq_mul] at kill
  obtain ⟨v,hv⟩ := hq 1
  have hb := syzygy_row_zero h π
    hx hy hz (q.comp e.toLinearMap)
    ((mul_eq_zero.mp kill).resolve_left ht) (e.symm v)
  change π (q (e (e.symm v))) = 0 at hb
  rw [e.apply_symm_apply,hv,map_one] at hb
  exact one_ne_zero hb

end P032Taylor
