/- UNCOMPILED exact finite-domain aggregation. -/
import Erdos934Cert.D4_C21
import Erdos934Cert.D4_C22
import Erdos934Cert.D4_C23
import Erdos934Cert.D6_C38
import Erdos934Cert.D6_C39
import Erdos934Cert.D6_C40
import Erdos934Cert.D6_C41
import Erdos934Cert.D6_C42
import Erdos934Cert.D6_C43
import Erdos934Cert.D6_C44
import Erdos934Cert.D6_C45
import Erdos934Cert.D6_C46
import Erdos934Cert.D6_C47
import Erdos934Cert.D6_C48
import Erdos934Cert.D6_C49
import Erdos934Cert.D6_C50
import Erdos934Cert.D6_C51
import Erdos934Cert.D6_N1_2_20
import Erdos934Cert.D6_N1_2_22
import Erdos934Cert.D6_N1_2_24
import Erdos934Cert.D6_N1_3_15
import Erdos934Cert.D6_N1_4_12
import Erdos934Cert.D6_N1_5_10
import Erdos934Cert.D6_N1_7_7
import Erdos934Cert.D6_N2_2_10
import Erdos934Cert.D6_N2_2_12
namespace Erdos934.AbelianSix.ProofData
theorem cyclic3_critical (n : ℕ) (hlo : 38≤n) (hhi : n≤51)
    (g : Fin 3 → ZMod n) (hg : DistinctPairs g) (hc : Covers (SignedK g)) :
    n=38 ∧ (Nonempty (SimpleGraph.addCayley (SignedK g) ≃g graph38 repA) ∨
      Nonempty (SimpleGraph.addCayley (SignedK g) ≃g graph38 repB)) := by
  interval_cases n
  · obtain ⟨a,b,c,hm,_,hs⟩ := D6_C38.normalize_cover g hg hc
    let t : TripleCode := (a.val,b.val,c.val)
    have hmem : t ∈ winning38 := D6_C38.winner_codes a b c hm
    have heq : D6_C38.decode ∘ tuple3 a b c = triple38 t := by
      funext i; fin_cases i <;> simp [D6_C38.decode,cyclicDecode,tuple3,triple38,t]
    have hGraph : SimpleGraph.addCayley (SignedK g) = graph38 t := by
      rw [← hs,heq]
      change SimpleGraph.addCayley (Signed (triple38 t)) = SimpleGraph.addCayley (signedFin (triple38 t) : Set Cyclic38)
      rw [signedFin_coe]
    refine ⟨rfl,?_⟩
    rw [hGraph]
    rcases listed_winner_iso t hmem with ha | hb
    · obtain ⟨e⟩ := ha
      exact Or.inl ⟨e.symm⟩
    · obtain ⟨e⟩ := hb
      exact Or.inr ⟨e.symm⟩
  · exact False.elim (D6_C39.no_cover g hg hc)
  · exact False.elim (D6_C40.no_cover g hg hc)
  · exact False.elim (D6_C41.no_cover g hg hc)
  · exact False.elim (D6_C42.no_cover g hg hc)
  · exact False.elim (D6_C43.no_cover g hg hc)
  · exact False.elim (D6_C44.no_cover g hg hc)
  · exact False.elim (D6_C45.no_cover g hg hc)
  · exact False.elim (D6_C46.no_cover g hg hc)
  · exact False.elim (D6_C47.no_cover g hg hc)
  · exact False.elim (D6_C48.no_cover g hg hc)
  · exact False.elim (D6_C49.no_cover g hg hc)
  · exact False.elim (D6_C50.no_cover g hg hc)
  · exact False.elim (D6_C51.no_cover g hg hc)
theorem noncyclic3_impossible (u v w : ℕ) (hm : (u,v,w) ∈ criticalNonCyclic)
    (g : Fin 3 → ThreeCyclic u v w) (hg : DistinctPairs g)
    (hc : Covers (SignedK g)) : False := by
  simp only [criticalNonCyclic,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact D6_N1_2_20.no_cover g hg hc
  · exact D6_N1_2_22.no_cover g hg hc
  · exact D6_N1_2_24.no_cover g hg hc
  · exact D6_N1_3_15.no_cover g hg hc
  · exact D6_N1_4_12.no_cover g hg hc
  · exact D6_N1_5_10.no_cover g hg hc
  · exact D6_N1_7_7.no_cover g hg hc
  · exact D6_N2_2_10.no_cover g hg hc
  · exact D6_N2_2_12.no_cover g hg hc
theorem cyclic2_critical (n : ℕ) (hlo : 21≤n) (hhi : n≤23)
    (g : Fin 2 → ZMod n) (hg : DistinctPairs g) (hc : Covers (SignedK g)) : n=21 := by
  interval_cases n
  · rfl
  · exact False.elim (D4_C22.no_cover g hg hc)
  · exact False.elim (D4_C23.no_cover g hg hc)
#print axioms cyclic3_critical
#print axioms noncyclic3_impossible
#print axioms cyclic2_critical
end Erdos934.AbelianSix.ProofData
