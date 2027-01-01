/-
  Non-vacuity test. Before the unary condition is imposed we construct
  the resolution beginning, both products, all word maps and relations.
-/
module
public import P032Transfer

@[expose] public section
noncomputable section
namespace P032Taylor
open IsLocalRing
open scoped TensorProduct
namespace TestCase

variable {R : Type} [CommRing R] [IsLocalRing R] {x y z : R}

def start [IsDomain R] (h : Regular x y z) (hx : residue R x = 0)
    (hy : residue R y = 0) (hz : residue R z = 0) : Beginning R (Three R) (Three R) R where
  f := d₁ x y z
  g := d₂ x y z
  h := d₃ x y z
  exact₁ := P032Taylor.exact₁ h
  exact₂ := P032Taylor.exact₂ h
  min₁ := by
    intro a ha
    obtain ⟨b,rfl⟩ := (P032Taylor.exact₁ h a).mp ha
    exact in_maximal ((minimal (residue R) _ _ _ hx hy hz).2.1 b)
  min₂ := by
    intro b hb
    obtain ⟨c,rfl⟩ := (P032Taylor.exact₂ h b).mp hb
    exact in_maximal ((minimal (residue R) _ _ _ hx hy hz).2.2 c)
  min₃ := by
    intro c hc
    have eq : c = 0 := exact₃ h (hc.trans (map_zero (d₃ x y z)).symm)
    rw [eq]
    exact Submodule.zero_mem _

def pair (x y : R) : Three R →ₗ[R] Three R →ₗ[R] Three R where
  toFun := taylorRight x y
  map_add' a b := by
    apply LinearMap.ext
    intro c
    change mul₁₁ x y (a+b) c = mul₁₁ x y a c + mul₁₁ x y b c
    rw [skew x y (a+b),skew x y a c,skew x y b c]
    change -(taylorRight x y c (a+b)) = -(taylorRight x y c a) + -(taylorRight x y c b)
    rw [map_add,neg_add]
  map_smul' r a := by
    apply LinearMap.ext
    intro c
    change mul₁₁ x y (r • a) c = r • mul₁₁ x y a c
    rw [skew x y (r • a),skew x y a c]
    change -(taylorRight x y c (r • a)) = r • -(taylorRight x y c a)
    rw [map_smul,smul_neg]

def chain [IsDomain R] (h : Regular x y z) (hx : residue R x = 0)
    (hy : residue R y = 0) (hz : residue R z = 0) : ChainProduct (start h hx hy hz) where
  p := 1
  L := LinearMap.id
  J := LinearMap.id
  L₂ := id
  pair := pair x y
  mix := mul₁₂ x y
  left₁ _ := (one_mul _).symm
  right₁ _ := (one_mul _).symm
  left₂ _ := rfl
  rule₁₁ := leibniz₁₁ x y z
  rule₁₂ := leibniz₁₂ x y z

def coefficient (x y : R) : Three R ⊗[R] Three R →ₗ[R] R :=
  (LinearMap.fst R R (R × R)).comp (TensorProduct.lift (pair x y))

def second (x y : R) : Words₂ R (Three R) (R × R) →ₗ[R] Three R where
  toFun p := (coefficient x y p.2,p.1)
  map_add' a b := by simp [Prod.mk_add_mk]
  map_smul' r a := by simp [Prod.smul_mk]

omit [IsLocalRing R] in
theorem second_onto (x y : R) : Function.Surjective (second x y) := by
  intro a
  refine ⟨(a.2,a.1 • (e₁ R ⊗ₜ[R] e₂ R)),?_⟩
  have e : coefficient x y (e₁ R ⊗ₜ[R] e₂ R) = 1 :=
    congrArg (fun v : Three R => v.1) (first_product x y)
  change (coefficient x y (a.1 • (e₁ R ⊗ₜ[R] e₂ R)),a.2) = a
  rw [map_smul,e,smul_eq_mul,mul_one]

theorem scalar_zero {r : R} (h : residue R r = 0) :
    (0:R) - r ∈ maximalIdeal R • (⊤ : Submodule R R) := by
  have e : 0-r ∈ maximalIdeal R := (residue_eq_zero_iff _).mp (by rw [map_sub,map_zero,h,sub_zero])
  simpa only [smul_eq_mul,mul_one] using
    (Submodule.smul_mem_smul e (Submodule.mem_top : (1:R) ∈ (⊤ : Submodule R R)))

/-- The trial letters are all of F₁, the last two directions of F₂ and
all of F₃. The length-two words in degree two retain just the first
coefficient. Both kinds of mixed words have zero image. -/
def data [IsDomain R] (h : Regular x y z) (hx : residue R x = 0)
    (hy : residue R y = 0) (hz : residue R z = 0) :
    WordData (start h hx hy hz) (Three R) (R × R) R where
  forward := chain h hx hy hz
  opposite := chain h hx hy hz
  unitF := map_one _
  unitO := map_one _
  a := LinearMap.id
  b := second x y
  c := LinearMap.id
  j := 0
  l := 0
  rel := LinearMap.ker (coefficient x y)
  gen₁ := fun a => ⟨a,rfl⟩
  gen₂ := second_onto x y
  gen₃ r := ⟨r,0,0,by simp⟩
  relations v t := by
    change (coefficient x y t,v) = ((0:R),(0:R × R)) ↔ v = 0 ∧ coefficient x y t = 0
    rw [Prod.mk.injEq,and_comm]
  concat₂ a b := by
    apply in_maximal
    change reduce (residue R) (((mul₁₁ x y a b).1,(0:R × R)) - mul₁₁ x y a b) = 0
    rw [red_sub,sub_eq_zero]
    simp [reduce,mul₁₁,hx,hy]
  concat₁₂ u t := scalar_zero (fibre₁₂ (residue R) x y hx hy u (second x y t))
  concat₂₁ v u := scalar_zero (fibre₁₂ (residue R) x y hx hy u (second x y (v,0)))

end TestCase

end P032Taylor
