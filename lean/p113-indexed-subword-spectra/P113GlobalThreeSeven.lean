import P113OriginalArity

/-! Candidate only: a thin original arity-seven positive result, independent
of the odd arity 9/11/13 obstruction. The finite binary classifier is proved
in the kernel; the alphabet and positive modulus transport are universal. -/
namespace P113Ternary
open OriginalBh

def sevenSignature (w : List Bool) : ℕ :=
  (w.sublistsLen 1).count [true] +
  36 * (w.sublistsLen 2).count [false,true] +
  1296 * (w.sublistsLen 3).count [false,false,true] +
  46656 * (w.sublistsLen 3).count [true,false,true]

def sevenFalseKeys : List ℕ := [
  0,1,2,3,37,74,1369,7921,13141,15842,
  19657,23763,26282,46694,52022,67718,94755,97346,102602,102675,
  140008,143966,147926,153328,154478,187995,188031,189436,190695,194546,
  194655,199802,199911,203835,246422,280013,281308,283935,283971,284117,
  287931,291891,291964,295815,329368,332032,375988,381171,381207,381316,
  385167,389091,420018,423904,431896,467969,470705,471964,518584,521248,
  562613,563981,567868]

def sevenGuess (w : List Bool) : Bool :=
  !(sevenFalseKeys.contains (sevenSignature w))

-- Each half exhausts only six Boolean cells with the fourth fixed.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem sevenGuess_false (a b c e f g : Bool) :
    sevenGuess [a,b,c,false,e,f,g]=false := by
  cases a <;> cases b <;> cases c <;> cases e <;> cases f <;> cases g <;>
    decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem sevenGuess_true (a b c e f g : Bool) :
    sevenGuess [a,b,c,true,e,f,g]=true := by
  cases a <;> cases b <;> cases c <;> cases e <;> cases f <;> cases g <;>
    decide +kernel

theorem sevenGuess_correct (a b c d e f g : Bool) :
    sevenGuess [a,b,c,d,e,f,g]=d := by
  cases d
  · exact sevenGuess_false a b c e f g
  · exact sevenGuess_true a b c e f g

theorem sevenSignature_of_perm (u v : List Bool)
    (h : ∀ n,n≤3→(u.sublistsLen n).Perm (v.sublistsLen n)) :
    sevenSignature u=sevenSignature v := by
  have h1:=List.perm_iff_count.mp (h 1 (by decide)) [true]
  have h2:=List.perm_iff_count.mp (h 2 (by decide)) [false,true]
  have h3:=List.perm_iff_count.mp (h 3 (by decide)) [false,false,true]
  have h4:=List.perm_iff_count.mp (h 3 (by decide)) [true,false,true]
  simp only [sevenSignature,h1,h2,h3,h4]

theorem seven_of_length {A : Type*} (w : List A) (h : w.length=7) :
    ∃ a b c d e f g : A,w=[a,b,c,d,e,f,g] := by
  rcases w with -|⟨a,w⟩
  · simp at h
  rcases w with -|⟨b,w⟩
  · simp at h
  rcases w with -|⟨c,w⟩
  · simp at h
  rcases w with -|⟨d,w⟩
  · simp at h
  rcases w with -|⟨e,w⟩
  · simp at h
  rcases w with -|⟨f,w⟩
  · simp at h
  rcases w with -|⟨g,w⟩
  · simp at h
  cases w with
  | nil => exact ⟨a,b,c,d,e,f,g,rfl⟩
  | cons i w => simp at h

theorem seven_count_bound {A : Type*} [DecidableEq A]
    (w : List A) (hw : w.length=7) (p : List A) (hp : p.length≤3) :
    (w.sublistsLen p.length).count p < 36 := by
  have hlen : (w.sublistsLen p.length).length = Nat.choose 7 p.length := by
    rw [List.length_sublistsLen,hw]
  have hchoose : Nat.choose 7 p.length < 36 := by
    have h:p.length=0 ∨ p.length=1 ∨ p.length=2 ∨ p.length=3 := by omega
    rcases h with h|h|h|h <;> rw [h] <;> decide
  have hc : (w.sublistsLen p.length).count p ≤ (w.sublistsLen p.length).length :=
    List.count_le_length
  omega

theorem seven_perm_of_mod {A : Type*} [DecidableEq A]
    {N : ℕ} (hN : 36≤N) (u v : List A) (hu:u.length=7) (hv:v.length=7)
    (h : ∀ p : List A,p.length≤3→
      (u.sublistsLen p.length).count p%N=(v.sublistsLen p.length).count p%N)
    (n : ℕ) (hn:n≤3) : (u.sublistsLen n).Perm (v.sublistsLen n) := by
  apply List.perm_iff_count.mpr
  intro p
  by_cases hp:p.length=n
  · rw [←hp]
    have hc:=h p (by omega)
    have hl:=Nat.mod_eq_of_lt (lt_of_lt_of_le (seven_count_bound u hu p (by omega)) hN)
    have hr:=Nat.mod_eq_of_lt (lt_of_lt_of_le (seven_count_bound v hv p (by omega)) hN)
    rwa [hl,hr] at hc
  · have h₁:p∉u.sublistsLen n := fun hm=>hp (List.length_of_sublistsLen hm)
    have h₂:p∉v.sublistsLen n := fun hm=>hp (List.length_of_sublistsLen hm)
    rw [List.count_eq_zero.mpr h₁,List.count_eq_zero.mpr h₂]

/-- Four indexed deck counts of each Boolean indicator image suffice to
recover the central entry; no restriction on the alphabet cardinality. -/
theorem seven_middle_of_mod {A : Type*} [DecidableEq A]
    {N : ℕ} (hN : 36≤N) (u v : List A) (hu:u.length=7) (hv:v.length=7)
    (h : ∀ p : List A,p.length≤3→
      (u.sublistsLen p.length).count p%N=(v.sublistsLen p.length).count p%N)
    (o : A) : u[3]?.getD o=v[3]?.getD o := by
  have hp:=seven_perm_of_mod hN u v hu hv h
  obtain ⟨a,b,c,d,e,f,g,rfl⟩:=seven_of_length u hu
  obtain ⟨a',b',c',d',e',f',g',rfl⟩:=seven_of_length v hv
  let F : A→Bool := fun x=>decide (x=d)
  have hm : ∀ n,n≤3→
      (([a,b,c,d,e,f,g].map F).sublistsLen n).Perm
        (([a',b',c',d',e',f',g'].map F).sublistsLen n) := by
    intro n hn
    rw [deck_map,deck_map]
    exact (hp n hn).map (List.map F)
  have hs:=sevenSignature_of_perm _ _ hm
  have hh:=congrArg (fun k=> !(sevenFalseKeys.contains k)) hs
  change sevenGuess [F a,F b,F c,F d,F e,F f,F g]=
    sevenGuess [F a',F b',F c',F d',F e',F f',F g'] at hh
  rw [sevenGuess_correct,sevenGuess_correct] at hh
  have ht:F d=true := by simp [F]
  have ht':F d'=true := hh.symm.trans ht
  change decide (d'=d)=true at ht'
  change d=d'
  exact (of_decide_eq_true ht').symm

def middleProjectionSeven : Tm 7 := .var 3

theorem middle_projection_global_seven {A : Type*} [DecidableEq A]
    (m:A→A→A→A) (o:A) {N:ℕ} (hN:36≤N) :
    GlobalModSym middleProjectionSeven m o 3 N := by
  intro u v hu hv h
  change u[3]?.getD o=v[3]?.getD o
  exact seven_middle_of_mod hN u v hu hv h o

theorem original_order3_middle_seven {h N : ℕ} (hN:36≤N) :
    GlobalModSym middleProjectionSeven (@OriginalBh.m h) (eO:B h) 3 N :=
  middle_projection_global_seven _ _ hN

-- Exact nonidentical words with the same third-order deck, so the
-- result is not based on (false) full deck reconstruction.
def sevenTradeL : List Bool := [true,false,false,false,true,true,false]
def sevenTradeR : List Bool := [false,true,true,false,false,false,true]

theorem seven_trade_perm (n : ℕ) (hn:n≤3) :
    (sevenTradeL.sublistsLen n).Perm (sevenTradeR.sublistsLen n) := by
  have h:n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide +kernel

theorem seven_trade_distinct : sevenTradeL≠sevenTradeR := by decide

theorem first_projection_not_global_seven {A : Type*} [DecidableEq A]
    (m : A→A→A→A) (o a b:A) (hab:a≠b) (N:ℕ) :
    ¬GlobalModSym (.var 0 : Tm 7) m o 3 N := by
  intro h
  let F:Bool→A := fun t=>if t then a else b
  have hE:=h (sevenTradeL.map F) (sevenTradeR.map F)
    (by simp [sevenTradeL]) (by simp [sevenTradeR])
    (by
      intro p hp
      apply congrArg (fun k:ℕ=>k%N)
      rw [deck_map,deck_map]
      exact List.perm_iff_count.mp ((seven_trade_perm p.length hp).map (List.map F)) p)
  change a=b at hE
  exact hab hE

#print axioms sevenGuess_correct
#print axioms seven_middle_of_mod
#print axioms original_order3_middle_seven
#print axioms seven_trade_perm
#print axioms first_projection_not_global_seven
end P113Ternary
