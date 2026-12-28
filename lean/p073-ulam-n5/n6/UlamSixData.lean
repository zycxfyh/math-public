import UlamSixRowsSample
import UlamSixRows0
import UlamSixRows1
import UlamSixRows2
import UlamSixRows3
import UlamSixRows4
import UlamSixRows5
import UlamSixRows6
namespace UlamSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem groups_all (q : Fin 72) : rowGroupCheck q = true := by
  fin_cases q
  · exact rowGroup0
  · exact rowGroup1
  · exact rowGroup2
  · exact rowGroup3
  · exact rowGroup4
  · exact rowGroup5
  · exact rowGroup6
  · exact rowGroup7
  · exact rowGroup8
  · exact rowGroup9
  · exact rowGroup10
  · exact rowGroup11
  · exact rowGroup12
  · exact rowGroup13
  · exact rowGroup14
  · exact rowGroup15
  · exact rowGroup16
  · exact rowGroup17
  · exact rowGroup18
  · exact rowGroup19
  · exact rowGroup20
  · exact rowGroup21
  · exact rowGroup22
  · exact rowGroup23
  · exact rowGroup24
  · exact rowGroup25
  · exact rowGroup26
  · exact rowGroup27
  · exact rowGroup28
  · exact rowGroup29
  · exact rowGroup30
  · exact rowGroup31
  · exact rowGroup32
  · exact rowGroup33
  · exact rowGroup34
  · exact rowGroup35
  · exact rowGroup36
  · exact rowGroup37
  · exact rowGroup38
  · exact rowGroup39
  · exact rowGroup40
  · exact rowGroup41
  · exact rowGroup42
  · exact rowGroup43
  · exact rowGroup44
  · exact rowGroup45
  · exact rowGroup46
  · exact rowGroup47
  · exact rowGroup48
  · exact rowGroup49
  · exact rowGroup50
  · exact rowGroup51
  · exact rowGroup52
  · exact rowGroup53
  · exact rowGroup54
  · exact rowGroup55
  · exact rowGroup56
  · exact rowGroup57
  · exact rowGroup58
  · exact rowGroup59
  · exact rowGroup60
  · exact rowGroup61
  · exact rowGroup62
  · exact rowGroup63
  · exact rowGroup64
  · exact rowGroup65
  · exact rowGroup66
  · exact rowGroup67
  · exact rowGroup68
  · exact rowGroup69
  · exact rowGroup70
  · exact rowGroup71

theorem inverse_left (i : Global) (x : Sym) : word6 i (pos6 i x) = x :=
  rowOK_left i (all_rows_ok groups_all i) x
theorem inverse_right (i : Global) (x : Sym) : pos6 i (word6 i x) = x :=
  rowOK_right i (all_rows_ok groups_all i) x
def perm6 (i : Global) : Perm6 where
  toFun := pos6 i
  invFun := word6 i
  left_inv := inverse_left i
  right_inv := inverse_right i
theorem code_step (i : Fin 719) : wordCode i.castSucc < wordCode i.succ := by
  have h := rowOK_code i.castSucc (by exact i.isLt) (all_rows_ok groups_all i.castSucc)
  have he : codeNext i.castSucc = i.succ := by
    apply Fin.ext
    simp [codeNext]
    omega
  simpa [he] using h
theorem perm_inj : Function.Injective perm6 := by
  intro i j h
  have hw : word6 i = word6 j := congrArg (fun p : Perm6 => p.symm.toFun) h
  apply (Fin.strictMono_iff_lt_succ.mpr code_step).injective
  unfold wordCode
  rw [hw]
theorem perm_surj : Function.Surjective perm6 := by
  have hc : Fintype.card Global = Fintype.card Perm6 := by rw [Fintype.card_perm]; decide
  exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hc)).mp perm_inj
noncomputable def allPerms : Global ≃ Perm6 := Equiv.ofBijective perm6 ⟨perm_inj,perm_surj⟩
theorem zero_perm : allPerms (0 : Global) = Equiv.refl Sym := by
  have h : ∀ x : Sym, pos6 0 x=x := by decide
  apply Equiv.ext
  exact h
end UlamSix

