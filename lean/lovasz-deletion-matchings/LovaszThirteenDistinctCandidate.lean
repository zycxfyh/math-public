import LovaszElevenFinal
namespace LovaszMin.ThirteenDistinctCandidate
open FourSmallGeneral BasisCatalog
abbrev V := Fin 13
abbrev Edge := V × V

def adjOf (es:List Edge)(a b:V) : Bool :=
  es.any (fun e=>(e.1==a && e.2==b)||(e.1==b && e.2==a))
def edgesA : List Edge := [(1,4),(4,7),(7,11),(5,8),(5,9),(2,10),(9,10),(3,8),(6,0),(0,12),(6,7),(6,11),(12,5),(12,9)]
def edgesB : List Edge := [(1,4),(4,7),(7,11),(5,8),(5,9),(2,10),(9,10),(3,8),(6,0),(0,12),(6,7),(6,5),(12,11),(12,9)]
def gA : Graph 13 := ⟨adjOf edgesA,by decide +kernel,by decide +kernel⟩
def gB : Graph 13 := ⟨adjOf edgesB,by decide +kernel,by decide +kernel⟩
def graphAt (k:Fin 3) : Graph 13 := if k=0 then g13 else if k=1 then gA else gB
def rootTable : Array (Array V) := #[#[0,1,2,3],#[11,1,2,3],#[11,1,2,3]]
def peelTable : Array (Array (List Edge)) := #[#[[(12,11),(1,4),(2,10),(3,8),(7,6),(5,9)],
[(4,7),(0,12),(2,10),(3,8),(11,6),(5,9)],
[(10,9),(0,12),(1,4),(3,8),(5,6),(7,11)],
[(8,5),(0,12),(1,4),(2,10),(9,6),(7,11)] ],
#[[(1,4),(2,10),(3,8),(7,6),(0,12),(5,9)],
[(4,7),(2,10),(3,8),(11,6),(0,12),(5,9)],
[(10,9),(1,4),(3,8),(5,12),(0,6),(7,11)],
[(8,5),(1,4),(2,10),(9,12),(0,6),(7,11)] ],
#[[(1,4),(2,10),(3,8),(7,6),(0,12),(5,9)],
[(4,7),(2,10),(3,8),(11,12),(0,6),(5,9)],
[(10,9),(1,4),(3,8),(5,6),(0,12),(7,11)],
[(8,5),(1,4),(2,10),(9,12),(0,6),(7,11)] ]]
def rootAt (k:Fin 3)(i:Fin 4) : V := (rootTable[k.val]!)[i.val]!
def pairsAt (k:Fin 3)(i:Fin 4) : List Edge := (peelTable[k.val]!)[i.val]!
def marksAt (k:Fin 3)(i:Fin 4) : Option V := some (rootAt k i)
def mateFrom (es:List Edge)(v:V) : V :=
  match es.find? (fun e=>e.1==v||e.2==v) with
  | none=>v
  | some e=>if e.1=v then e.2 else e.1
def chosen (k:Fin 3)(i:Fin 4) : V→V := mateFrom (pairsAt k i)

/-- Actual leaf-removal certificate, with a proof valid for every matching,
not a complete matching search or a claim from a model. -/
def peelCheck {n:Nat}(g:Graph n) : List (Fin n)→List (Fin n×Fin n)→Bool
  | _,[]=>true
  | used,(a,b)::rest=>
    decide (a∉used∧b∉used∧a≠b) && g.adj a b &&
    (List.finRange n).all (fun v=> !(g.adj a v)||decide (v=b∨v∈used)) &&
    peelCheck g (a::b::used) rest

theorem peel_forces {n:Nat}{g:Graph n}{r:Fin n}{m:Fin n→Fin n}
    (hm:Matching g (some r) m) (used:List (Fin n))(pairs:List (Fin n×Fin n))
    (hr:r∈used)(hclosed:∀ v∈used,m v∈used)(hc:peelCheck g used pairs=true) :
    ∀ e∈pairs,m e.1=e.2∧m e.2=e.1 := by
  induction pairs generalizing used with
  | nil=>simp
  | cons pair rest ih=>
    obtain ⟨a,b⟩:=pair
    simp only [peelCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hnew,_⟩,hLeaf⟩,hrest⟩:=hc
    have hd : some r≠some a:=fun h=>hnew.1 ((Option.some.inj h) ▸ hr)
    have hAdj: g.adj a (m a)=true:=(hm.2 a hd).2.2
    have hn:m a∉used:=by
      intro he
      have hMem:=hclosed (m a) he
      rw [mate_involution hm a] at hMem
      exact hnew.1 hMem
    have hLeaf' := List.all_eq_true.mp hLeaf (m a) (by simp)
    have he:m a=b∨m a∈used:=by simpa [hAdj] using hLeaf'
    have hAB:m a=b:=he.resolve_right hn
    have hBA:m b=a:=backwardPartner hm hd hAB
    have hclosed':∀ v∈a::b::used,m v∈a::b::used:=by
      intro v hv
      rcases List.mem_cons.mp hv with (rfl|hv)
      · simp [hAB]
      rcases List.mem_cons.mp hv with (rfl|hv)
      · simp [hBA]
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (hclosed v hv))))
    have htail:=ih (a::b::used) (by simp [hr]) hclosed' hrest
    intro e he
    rcases List.mem_cons.mp he with (rfl|he)
    · exact ⟨hAB,hBA⟩
    · exact htail e he

def coverVertices (k:Fin 3)(i:Fin 4) : Bool :=
  (List.finRange 13).all (fun v=>(v==rootAt k i)||(pairsAt k i).any (fun e=>v==e.1||v==e.2))

theorem all_peels_true : ∀ k i,peelCheck (graphAt k) [rootAt k i] (pairsAt k i)=true := by decide +kernel
theorem all_mates_true : ∀ k i,matchingB (graphAt k) (marksAt k i) (chosen k i)=true := by decide +kernel
theorem all_vertices_covered : ∀ k i,coverVertices k i=true := by decide +kernel

theorem actual_chosen (k:Fin 3)(i:Fin 4):Matching (graphAt k) (marksAt k i) (chosen k i) :=
  (matchingB_iff _ _ _).mp (all_mates_true k i)

theorem forces_all (k:Fin 3)(i:Fin 4)(m:V→V)(hm:Matching (graphAt k) (marksAt k i) m) :
    ∀ e∈pairsAt k i,m e.1=e.2∧m e.2=e.1 := by
  have hr:m (rootAt k i)=rootAt k i:=hm.1 _ rfl
  apply peel_forces hm [rootAt k i] (pairsAt k i) (by simp) ?_ (all_peels_true k i)
  intro v hv
  have h:v=rootAt k i:=by simpa using hv
  simp [h,hr]

theorem unique_selected (k:Fin 3)(i:Fin 4)(m:V→V)(hm:Matching (graphAt k) (marksAt k i) m) :
    m=chosen k i := by
  funext v
  have hc0:=all_vertices_covered k i
  unfold coverVertices at hc0
  have h:=List.all_eq_true.mp hc0 v (by simp)
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with hv|hv
  · have e:v=rootAt k i:=hv
    exact (hm.1 v (by simp [marksAt,e])).trans ((actual_chosen k i).1 v (by simp [marksAt,e])).symm
  · obtain ⟨e,he,hp⟩:=List.any_eq_true.mp hv
    have hu:=forces_all k i m hm e he
    have hc:=forces_all k i (chosen k i) (actual_chosen k i) e he
    simp only [Bool.or_eq_true,beq_iff_eq] at hp
    rcases hp with hf|hf
    · have hEq:v=e.1:=hf
      simpa [hEq] using hu.1.trans hc.1.symm
    · have hEq:v=e.2:=hf
      simpa [hEq] using hu.2.trans hc.2.symm

theorem all_edges_covered : ∀ (k:Fin 3)(a b:V),(graphAt k).adj a b=true→
    ∃ i:Fin 4,marksAt k i≠some a∧marksAt k i≠some b∧(chosen k i a=b∨chosen k i b=a) := by decide +kernel

theorem admissible (k:Fin 3):AdmissibleT (graphAt k) (marksAt k) :=
  fun i=>⟨chosen k i,actual_chosen k i⟩

theorem minimal (k:Fin 3):MinimalT (graphAt k) (marksAt k) := by
  intro a b he
  obtain ⟨i,ha,hb,hm⟩:=all_edges_covered k a b he
  exact ⟨i,forced_remove ha hb (fun m h=>by rw [unique_selected k i m h];exact hm)⟩

theorem high_count_true : ∀ k:Fin 3,(High (graphAt k)).card=5 := by decide +kernel
theorem degree_original_four : degree (graphAt 0) 6=4 := by decide +kernel
theorem degree_split_le_three : ∀ k:Fin 3,k≠0→∀ v:V,degree (graphAt k) v≤3 := by decide +kernel

def triangleCount (G:Graph 13) : Nat :=
  (List.finRange 13).foldr (fun a n=>
    n+(List.finRange 13).foldr (fun b m=>
      m+(List.finRange 13).countP (fun c=>decide (a<b∧b<c)&&G.adj a b&&G.adj b c&&G.adj c a)) 0) 0
theorem triangles_original : triangleCount (graphAt 0)=2 := by decide +kernel
theorem triangles_split_A : triangleCount (graphAt 1)=2 := by decide +kernel
theorem triangles_split_B : triangleCount (graphAt 2)=0 := by decide +kernel
theorem B_triangle_free : ∀ a b c:V,¬ ((graphAt 2).adj a b=true∧(graphAt 2).adj b c=true∧(graphAt 2).adj c a=true) := by decide +kernel

theorem nonbip (k:Fin 3):¬ Bipartite (graphAt k) := by
  fin_cases k
  · exact g13_nonbipartite
  · rintro ⟨c,h⟩
    have h1:=h 6 7 (by decide +kernel)
    have h2:=h 7 11 (by decide +kernel)
    have h3:=h 11 6 (by decide +kernel)
    cases h6:c 6 <;> cases h7:c 7 <;> cases h11:c 11 <;> simp_all
  · rintro ⟨c,h⟩
    have h1:=h 6 7 (by decide +kernel)
    have h2:=h 7 11 (by decide +kernel)
    have h3:=h 11 12 (by decide +kernel)
    have h4:=h 12 0 (by decide +kernel)
    have h5:=h 0 6 (by decide +kernel)
    cases h6:c 6 <;> cases h7:c 7 <;> cases h11:c 11 <;> cases h12:c 12 <;> cases h0:c 0 <;> simp_all

noncomputable section
open Classical

def NativeWitness (G:SimpleGraph V) : Prop :=
  ∃ Z:Fin 4→Finset V,
    (∀ i,(Z i).card≤1) ∧
    (∀ i,∃ M:G.Subgraph,M.verts=(↑(Z i):Set V)ᶜ∧M.IsMatching) ∧
    (∀ a b,G.Adj a b→∃ i,¬∃ M:(nativeRemove G a b).Subgraph,M.verts=(↑(Z i):Set V)ᶜ∧M.IsMatching) ∧
    ¬NativeBipartite G ∧ 4<(Finset.univ.filter fun v=>3≤G.degree v).card

theorem degree_decode (g:Graph 13)(v:V): (decode g).degree v=degree g v := by
  rw [←nativeDegree_eq_mathlib]
  have h:=degree_transport (Equiv.refl V) (decode g) v
  simpa [encode_decode] using h.symm

theorem native_witness (k:Fin 3) : NativeWitness (decode (graphAt k)) := by
  let e:=Equiv.refl V
  let G:=decode (graphAt k)
  let Z:Fin 4→Finset V:=fun i=>{rootAt k i}
  have hZ(i:Fin 4)(v:V):v∈Z i↔marksAt k i=some (e v):=by simp [Z,marksAt,e,eq_comm]
  have he:encode e G=graphAt k:=encode_decode _
  refine ⟨Z,(fun i=>by simp [Z]),?_,?_,?_,?_⟩
  · intro i
    apply (nativePerfect_iff_subgraphMatching G (Z i)).mp
    apply (pairing_transport e G (Z i) (marksAt k i) (hZ i)).mpr
    rw [he];exact admissible k i
  · intro a b hab
    have ha:(graphAt k).adj a b=true:=by rw [←he];exact (encode_adj e G a b).mpr hab
    obtain ⟨i,hi⟩:=minimal k a b ha
    refine ⟨i,?_⟩
    intro hp
    apply hi
    have ht:=(pairing_transport e (nativeRemove G a b) (Z i) (marksAt k i) (hZ i)).mp ((nativePerfect_iff_subgraphMatching _ _).mpr hp)
    rw [encode_remove,he] at ht
    exact ht
  · intro hb
    exact nonbip k (by simpa [he] using (bipartite_transport e G).mp hb)
  · have hcard: (Finset.univ.filter fun v=>3≤G.degree v).card=(High (graphAt k)).card:=by
      congr 1
      ext v
      simp [G,High,degree_decode]
    rw [hcard,high_count_true]; decide

theorem no_iso_original_to_split (k:Fin 3)(hk:k≠0) : ¬ Nonempty (decode (graphAt 0) ≃g decode (graphAt k)) := by
  rintro ⟨f⟩
  have hdeg:=f.degree_eq (6:V)
  rw [degree_decode,degree_decode,degree_original_four] at hdeg
  have h3:=degree_split_le_three k hk (f 6)
  omega

theorem no_iso_A_B : ¬ Nonempty (decode (graphAt 1) ≃g decode (graphAt 2)) := by
  rintro ⟨f⟩
  have h1:(decode (graphAt 1)).Adj 6 7:=by change (graphAt 1).adj 6 7=true; decide +kernel
  have h2:(decode (graphAt 1)).Adj 7 11:=by change (graphAt 1).adj 7 11=true; decide +kernel
  have h3:(decode (graphAt 1)).Adj 11 6:=by change (graphAt 1).adj 11 6=true; decide +kernel
  exact B_triangle_free (f 6) (f 7) (f 11)
    ⟨f.map_adj_iff.mpr h1,f.map_adj_iff.mpr h2,f.map_adj_iff.mpr h3⟩

theorem pairwise_noniso : ∀ i j:Fin 3,i≠j→¬ Nonempty (decode (graphAt i) ≃g decode (graphAt j)) := by
  intro i j hne hi
  fin_cases i <;> fin_cases j
  · exact hne rfl
  · exact no_iso_original_to_split 1 (by decide) hi
  · exact no_iso_original_to_split 2 (by decide) hi
  · obtain ⟨e⟩:=hi;exact no_iso_original_to_split 1 (by decide) ⟨e.symm⟩
  · exact hne rfl
  · exact no_iso_A_B hi
  · obtain ⟨e⟩:=hi;exact no_iso_original_to_split 2 (by decide) ⟨e.symm⟩
  · obtain ⟨e⟩:=hi;exact no_iso_A_B ⟨e.symm⟩
  · exact hne rfl

/-- At least three nonisomorphic minimum-order counterexample graphs.
No claim that these exhaust all isomorphism types. -/
theorem at_least_three_minimal_counterexamples :
    ∃ f:Fin 3→SimpleGraph V,(∀ k,NativeWitness (f k)) ∧
      (∀ i j,i≠j→¬Nonempty (f i≃g f j)) ∧
      IsLeast {n : Nat|ElevenFinal.CounterexampleAt n} 13 :=
  ⟨fun k=>decode (graphAt k),native_witness,pairwise_noniso,ElevenFinal.minimum_counterexample_order⟩

#print axioms peel_forces
#print axioms unique_selected
#print axioms native_witness
#print axioms pairwise_noniso
#print axioms at_least_three_minimal_counterexamples
end
end LovaszMin.ThirteenDistinctCandidate
