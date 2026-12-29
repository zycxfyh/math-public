import RankFiveQ1RepeatedScale

noncomputable section
namespace RankFiveQ1MinWordClosure
open RankFiveInvariantTransfer RankFiveQ1DoubleWord
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

/-- Actual stable-module generation interface inherited from monogenicity. -/
def Gen (A N:E)(v w:W):Prop:=∀S:Submodule K W,Stable A N S→v∈S→w∈S→S=⊤

theorem op_of_generators (A N:E)(v w:W)(gen:Gen A N v w)(k:ℕ)
    (hv:∀l:List Bool,k≤l.count true→word A N l v=0)
    (hw:∀l:List Bool,k≤l.count true→word A N l w=0):
    ∀l:List Bool,k≤l.count true→word A N l=0:=by
  let S:Submodule K W:={
    carrier:={x|∀l:List Bool,k≤l.count true→word A N l x=0}
    zero_mem':=by intro l hl; exact map_zero _
    add_mem':=by intro x y hx hy l hl; rw [map_add,hx _ hl,hy _ hl,zero_add]
    smul_mem':=by intro c x hx l hl; rw [map_smul,hx _ hl,smul_zero]}
  have stable:Stable A N S:=by
    constructor
    · intro x hx l hl
      have hh:=hx (l++[true]) (by simp [List.count_append];omega)
      rw [word_append] at hh
      simpa [word,letter,Module.End.mul_apply] using hh
    · intro x hx l hl
      have hh:=hx (l++[false]) (by simpa [List.count_append] using hl)
      rw [word_append] at hh
      simpa [word,letter,Module.End.mul_apply] using hh
  have hS:=gen S stable hv hw
  intro l hl
  ext x
  have hx:x∈S:=by rw [hS]; exact Submodule.mem_top
  exact hx _ hl

/-- Convert vanishing on the normalized shifted/scaled generators
to the original monogenic generation property (no new algebra framework). -/
theorem shifted_gen (A B N:E)(b:K)(hB:B=b • 1+N)(v w:W)(g:Gen A B v w):Gen A N v w:=by
  intro S hS hv hw
  apply g S ⟨hS.1,?_⟩ hv hw
  intro x hx
  rw [hB]
  change b • x+N x∈S
  exact S.add_mem (S.smul_mem _ hx) (hS.2 _ hx)

theorem scaled_gen (A N:E)(s:K)(hs:s≠0)(v w:W)(g:Gen A N v w):
    Gen ((s^2)⁻¹ • A) (s⁻¹ • N) v (s⁻¹ • w):=by
  intro S hS hv hw
  have hw':w∈S:=by
    have hh:=S.smul_mem s hw
    rwa [smul_smul,mul_inv_cancel₀ hs,one_smul] at hh
  refine g S ⟨?_,?_⟩ hv hw'
  · intro x hx
    have hh:=S.smul_mem (s^2) (hS.1 _ hx)
    change s^2 • ((s^2)⁻¹ • A x)∈S at hh
    rwa [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hs),one_smul] at hh
  · intro x hx
    have hh:=S.smul_mem s (hS.2 _ hx)
    change s • (s⁻¹ • N x)∈S at hh
    rwa [smul_smul,mul_inv_cancel₀ hs,one_smul] at hh

#print axioms op_of_generators
#print axioms shifted_gen
#print axioms scaled_gen
end RankFiveQ1MinWordClosure