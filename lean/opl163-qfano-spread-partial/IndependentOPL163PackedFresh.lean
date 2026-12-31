import OPL163PackedTerminal
namespace IndependentOPL163PackedFresh
open OPL163
theorem literal_triples (i j k : SpreadId) (hij : i < j) (hjk : j < k)
    (dij : Disjoint (spread i) (spread j))
    (dik : Disjoint (spread i) (spread k)) (djk : Disjoint (spread j) (spread k)) :
    good3 i j k = 2 ∨ good3 i j k = 7 :=
  triple_spectrum_fast i j k hij hjk dij dik djk
theorem literal_quads (i j k l : SpreadId) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (dij : Disjoint (spread i) (spread j)) (dik : Disjoint (spread i) (spread k))
    (djk : Disjoint (spread j) (spread k)) (dil : Disjoint (spread i) (spread l))
    (djl : Disjoint (spread j) (spread l)) (dkl : Disjoint (spread k) (spread l)) :
    good4 i j k l = 2 ∨ good4 i j k l = 7 :=
  quadruple_spectrum_fast i j k l hij hjk hkl dij dik djk dil djl dkl
#print axioms OPL163.unpack_packed
#print axioms OPL163.laterFast_eq
#print axioms OPL163.good3Fast_eq
#print axioms OPL163.good4Fast_eq
#print axioms OPL163.rowFast0
#print axioms OPL163.rowFast1
#print axioms OPL163.rowFast2
#print axioms OPL163.rowFast3
#print axioms OPL163.rowFast4
#print axioms OPL163.rowFast5
#print axioms OPL163.rowFast6
#print axioms OPL163.rowFast7
#print axioms OPL163.rowFast8
#print axioms OPL163.rowFast9
#print axioms OPL163.rowFast10
#print axioms OPL163.rowFast11
#print axioms OPL163.rowFast12
#print axioms OPL163.rowFast13
#print axioms OPL163.rowFast14
#print axioms OPL163.rowFast15
#print axioms OPL163.rowFast16
#print axioms OPL163.rowFast17
#print axioms OPL163.rowFast18
#print axioms OPL163.rowFast19
#print axioms OPL163.rowFast20
#print axioms OPL163.rowFast21
#print axioms OPL163.rowFast22
#print axioms OPL163.rowFast23
#print axioms OPL163.rowFast24
#print axioms OPL163.rowFast25
#print axioms OPL163.rowFast26
#print axioms OPL163.rowFast27
#print axioms OPL163.rowFast28
#print axioms OPL163.rowFast29
#print axioms OPL163.rowFast30
#print axioms OPL163.rowFast31
#print axioms OPL163.rowFast32
#print axioms OPL163.rowFast33
#print axioms OPL163.rowFast34
#print axioms OPL163.rowFast35
#print axioms OPL163.rowFast36
#print axioms OPL163.rowFast37
#print axioms OPL163.rowFast38
#print axioms OPL163.rowFast39
#print axioms OPL163.rowFast40
#print axioms OPL163.rowFast41
#print axioms OPL163.rowFast42
#print axioms OPL163.rowFast43
#print axioms OPL163.rowFast44
#print axioms OPL163.rowFast45
#print axioms OPL163.rowFast46
#print axioms OPL163.rowFast47
#print axioms OPL163.rowFast48
#print axioms OPL163.rowFast49
#print axioms OPL163.rowFast50
#print axioms OPL163.rowFast51
#print axioms OPL163.rowFast52
#print axioms OPL163.rowFast53
#print axioms OPL163.rowFast54
#print axioms OPL163.rowFast55
#print axioms OPL163.allRowsFast
#print axioms OPL163.spread_table_iff_fast
#print axioms OPL163.all_labels_valid_fast
#print axioms OPL163.triple_spectrum_fast
#print axioms OPL163.quadruple_spectrum_fast
#print axioms literal_triples
#print axioms literal_quads
end IndependentOPL163PackedFresh
