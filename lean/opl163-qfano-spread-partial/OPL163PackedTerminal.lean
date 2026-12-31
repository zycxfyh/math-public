import OPL163PackedPilot
import OPL163PackedRows0
import OPL163PackedRows1
import OPL163PackedRows2
import OPL163PackedRows3
import OPL163PackedRows4
import OPL163PackedRows5
import OPL163PackedRows6
import OPL163PackedRows7
import OPL163PackedRows8
namespace OPL163

theorem allRowsFast (i : SpreadId) : RowFast i := by
  fin_cases i
  · exact rowFast0
  · exact rowFast1
  · exact rowFast2
  · exact rowFast3
  · exact rowFast4
  · exact rowFast5
  · exact rowFast6
  · exact rowFast7
  · exact rowFast8
  · exact rowFast9
  · exact rowFast10
  · exact rowFast11
  · exact rowFast12
  · exact rowFast13
  · exact rowFast14
  · exact rowFast15
  · exact rowFast16
  · exact rowFast17
  · exact rowFast18
  · exact rowFast19
  · exact rowFast20
  · exact rowFast21
  · exact rowFast22
  · exact rowFast23
  · exact rowFast24
  · exact rowFast25
  · exact rowFast26
  · exact rowFast27
  · exact rowFast28
  · exact rowFast29
  · exact rowFast30
  · exact rowFast31
  · exact rowFast32
  · exact rowFast33
  · exact rowFast34
  · exact rowFast35
  · exact rowFast36
  · exact rowFast37
  · exact rowFast38
  · exact rowFast39
  · exact rowFast40
  · exact rowFast41
  · exact rowFast42
  · exact rowFast43
  · exact rowFast44
  · exact rowFast45
  · exact rowFast46
  · exact rowFast47
  · exact rowFast48
  · exact rowFast49
  · exact rowFast50
  · exact rowFast51
  · exact rowFast52
  · exact rowFast53
  · exact rowFast54
  · exact rowFast55

theorem spread_table_iff_fast (S : Finset LineId) :
    isSpread S ↔ ∃ i : SpreadId, spread i = S := by
  refine ⟨spread_complete S, ?_⟩
  rintro ⟨i, rfl⟩
  exact (allRowsFast i).2.2.2

theorem all_labels_valid_fast (i : SpreadId) (h : Point) : labelValid i h :=
  (allRowsFast i).2.2.1 h

theorem triple_spectrum_fast (i j k : SpreadId) (hij : i < j) (hjk : j < k)
    (dij : Disjoint (spread i) (spread j))
    (dik : Disjoint (spread i) (spread k))
    (djk : Disjoint (spread j) (spread k)) :
    good3 i j k = 2 ∨ good3 i j k = 7 :=
  fastRow_triple i j k (allRowsFast i) hij hjk dij dik djk

theorem quadruple_spectrum_fast (i j k l : SpreadId)
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (dij : Disjoint (spread i) (spread j))
    (dik : Disjoint (spread i) (spread k))
    (djk : Disjoint (spread j) (spread k))
    (dil : Disjoint (spread i) (spread l))
    (djl : Disjoint (spread j) (spread l))
    (dkl : Disjoint (spread k) (spread l)) :
    good4 i j k l = 2 ∨ good4 i j k l = 7 :=
  fastRow_quad i j k l (allRowsFast i) hij hjk hkl dij dik djk dil djl dkl

end OPL163
