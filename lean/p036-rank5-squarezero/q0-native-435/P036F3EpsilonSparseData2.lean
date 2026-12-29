import P036F3EpsilonSparseRows
set_option maxRecDepth 4096
namespace P036F3EpsilonCert
open P036F3PointwiseCert RankFiveQ1DoubleWord P036F3Epsilon
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W
def cert27:Cert:={goal:=[(([true,false,true,true,false],true),1)],coeffs:=[(33,2),(11,1),(31,2),(83,1),(79,2),(67,2),(65,1),(51,2),(47,2),(104,2),(82,2),(22,1),(66,1),(12,1),(64,2),(100,2),(17,1),(72,2),(78,1),(73,2),(101,1),(50,2),(40,2),(30,2),(46,2),(41,1),(32,2)],tail:=[(([false,false,false,true,true,true],true),1),(([false,false,false,false,false,true],true),2),(([true,false,false,true,true,false],true),2),(([true,false,true,false,true,false],true),2),(([true,false,true,true,false,false],true),2),(([true,true,false,false,true,false],true),2),(([true,true,false,true,false,false],true),2),(([true,true,true,false,false,false],true),2),(([true,true,true,true,true,false],true),2),(([false,false,false,true,false,true],false),1),(([false,false,false,false,true,true],false),2),(([false,false,true,false,false,true],false),2),(([false,false,true,true,true,true],false),2),(([false,false,true,false,true,false],false),1),(([false,false,true,true,false,false],false),1),(([false,true,false,true,false,false],false),2),(([false,true,true,false,false,false],false),2),(([true,false,false,true,false,false],false),2),(([true,false,true,false,false,false],false),2),(([true,true,true,true,false,false],false),2),(([false,false,false,false,true,false],true),1),(([false,false,false,true,false,false],true),1),(([false,true,false,false,true,false],false),2),(([false,true,true,true,true,false],false),2),(([true,false,false,false,true,false],false),2),(([true,false,true,true,true,false],false),2),(([true,true,false,true,true,false],false),2),(([true,true,true,false,true,false],false),2)]}
theorem cert27_good:good rows cert27=true:=by decide
theorem cert27_tail:tailLong cert27.tail=true:=by decide
theorem cut27 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,false,true,true,false] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert27 cert27_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert27.tail cert27_tail hv hw] at hh
  simpa [cert27,eval,val] using hh

def cert28:Cert:={goal:=[(([false,true,true,true,false],false),1)],coeffs:=[(10,2),(20,1),(82,2),(72,2),(50,1),(40,1),(105,1),(83,1),(33,1),(23,2),(67,2),(13,2),(31,1),(51,1),(65,1),(101,1),(41,1),(47,1),(100,1),(73,1),(79,2)],tail:=[(([false,false,false,true,true,true],false),2),(([false,true,false,true,true,false],false),2),(([false,true,true,false,true,false],false),2),(([false,true,true,true,false,false],false),2),(([false,false,false,false,false,true],false),1),(([false,false,false,false,true,false],false),1),(([false,false,false,true,false,false],false),1),(([false,false,false,true,false,true],true),2),(([false,false,false,false,true,true],true),1),(([false,false,true,false,true,true],false),1),(([false,false,true,true,false,true],false),1),(([false,false,true,false,true,false],true),1),(([false,false,true,true,false,false],true),1),(([false,true,false,false,true,false],true),1),(([false,true,false,true,false,false],true),1),(([false,true,true,false,false,false],true),1),(([false,true,true,true,true,false],true),1),(([true,false,false,false,true,false],true),1),(([true,false,false,true,false,false],true),1),(([true,false,true,false,false,false],true),1),(([true,false,true,true,true,false],true),1),(([true,true,false,true,true,false],true),1),(([true,true,true,false,true,false],true),1),(([true,true,true,true,false,false],true),1)]}
theorem cert28_good:good rows cert28=true:=by decide
theorem cert28_tail:tailLong cert28.tail=true:=by decide
theorem cut28 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,true,true,true,false] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert28 cert28_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert28.tail cert28_tail hv hw] at hh
  simpa [cert28,eval,val] using hh

def cert29:Cert:={goal:=[(([false,true,true,true,false],true),1)],coeffs:=[(11,2),(21,1),(83,2),(73,2),(51,1),(41,1),(104,1),(82,1),(22,2),(66,2),(12,2),(64,1),(100,1),(72,1),(78,2),(101,2),(50,1),(40,1),(30,1),(46,1),(32,1)],tail:=[(([false,false,false,true,true,true],true),2),(([false,true,false,true,true,false],true),2),(([false,true,true,false,true,false],true),2),(([false,true,true,true,false,false],true),2),(([false,false,false,false,false,true],true),1),(([false,false,false,false,true,false],true),1),(([false,false,false,true,false,false],true),1),(([false,false,false,true,false,true],false),2),(([false,false,true,false,false,false],true),2),(([false,false,true,true,true,false],true),2),(([false,false,false,false,true,true],false),1),(([false,false,true,false,false,true],false),1),(([false,false,true,true,true,true],false),1),(([false,false,true,false,true,false],false),2),(([false,false,true,true,false,false],false),2),(([false,true,false,true,false,false],false),1),(([false,true,true,false,false,false],false),1),(([true,false,false,true,false,false],false),1),(([true,false,true,false,false,false],false),1),(([true,true,true,true,false,false],false),1),(([false,true,false,false,true,false],false),1),(([false,true,true,true,true,false],false),1),(([true,false,false,false,true,false],false),1),(([true,false,true,true,true,false],false),1),(([true,true,false,true,true,false],false),1),(([true,true,true,false,true,false],false),1)]}
theorem cert29_good:good rows cert29=true:=by decide
theorem cert29_tail:tailLong cert29.tail=true:=by decide
theorem cut29 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,true,true,true,false] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert29 cert29_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert29.tail cert29_tail hv hw] at hh
  simpa [cert29,eval,val] using hh

def cert30:Cert:={goal:=[(([true,true,true,true,false],false),1)],coeffs:=[(104,1)],tail:=[]}
theorem cert30_good:good rows cert30=true:=by decide
theorem cert30_tail:tailLong cert30.tail=true:=by decide
theorem cut30 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,true,true,true,false] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert30 cert30_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert30.tail cert30_tail hv hw] at hh
  simpa [cert30,eval,val] using hh

def cert31:Cert:={goal:=[(([true,true,true,true,false],true),1)],coeffs:=[(105,1)],tail:=[]}
theorem cert31_good:good rows cert31=true:=by decide
theorem cert31_tail:tailLong cert31.tail=true:=by decide
theorem cut31 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,true,true,true,false] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert31 cert31_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert31.tail cert31_tail hv hw] at hh
  simpa [cert31,eval,val] using hh

def cert32:Cert:={goal:=[(([false,false,false,false,true],false),1)],coeffs:=[(10,1)],tail:=[(([false,false,false,false,false,true],false),1)]}
theorem cert32_good:good rows cert32=true:=by decide
theorem cert32_tail:tailLong cert32.tail=true:=by decide
theorem cut32 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,false,false,false,true] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert32 cert32_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert32.tail cert32_tail hv hw] at hh
  simpa [cert32,eval,val] using hh

def cert33:Cert:={goal:=[(([false,false,false,false,true],true),1)],coeffs:=[(11,1)],tail:=[(([false,false,false,false,false,true],true),1)]}
theorem cert33_good:good rows cert33=true:=by decide
theorem cert33_tail:tailLong cert33.tail=true:=by decide
theorem cut33 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,false,false,false,true] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert33 cert33_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert33.tail cert33_tail hv hw] at hh
  simpa [cert33,eval,val] using hh

def cert34:Cert:={goal:=[(([true,false,false,false,true],false),1)],coeffs:=[(18,1)],tail:=[(([true,false,false,false,false,true],false),1)]}
theorem cert34_good:good rows cert34=true:=by decide
theorem cert34_tail:tailLong cert34.tail=true:=by decide
theorem cut34 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,false,false,false,true] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert34 cert34_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert34.tail cert34_tail hv hw] at hh
  simpa [cert34,eval,val] using hh

def cert35:Cert:={goal:=[(([true,false,false,false,true],true),1)],coeffs:=[(19,1)],tail:=[(([true,false,false,false,false,true],true),1)]}
theorem cert35_good:good rows cert35=true:=by decide
theorem cert35_tail:tailLong cert35.tail=true:=by decide
theorem cut35 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,false,false,false,true] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert35 cert35_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert35.tail cert35_tail hv hw] at hh
  simpa [cert35,eval,val] using hh

def cert36:Cert:={goal:=[(([false,true,false,false,true],false),1)],coeffs:=[(34,2),(18,2),(74,1),(42,2),(80,2),(48,2),(68,2),(36,2),(64,2),(56,1),(50,1),(52,1),(54,1),(86,1),(72,1),(40,1),(84,1),(32,2),(78,2),(22,1),(6,1),(46,1)],tail:=[(([false,false,false,false,false,true],false),2),(([false,false,true,true,false,true],false),2),(([true,true,false,false,false,true],false),2),(([true,true,true,true,false,true],false),2),(([false,false,false,true,false,true],false),2),(([false,false,true,false,false,true],false),2),(([false,true,false,false,false,true],false),1),(([false,true,true,true,false,true],false),1),(([true,false,true,true,false,true],false),1),(([true,true,false,true,false,true],false),2),(([true,true,true,false,false,true],false),2),(([false,false,false,true,false,false],false),2),(([false,false,true,false,false,false],false),2),(([true,true,false,true,false,false],false),2),(([true,true,true,false,false,false],false),2),(([true,true,false,false,true,true],false),1),(([true,true,true,true,true,true],false),1),(([false,false,false,false,true,true],false),1),(([false,false,true,true,true,true],false),1),(([false,true,false,true,true,false],false),1),(([false,true,true,false,true,false],false),1),(([false,true,false,false,true,true],false),1),(([false,true,true,true,true,true],false),1),(([false,false,true,true,false,false],false),2),(([false,true,false,false,true,false],false),1),(([false,true,true,true,true,false],false),1),(([false,true,false,true,false,false],false),1),(([false,true,true,false,false,false],false),1),(([true,false,false,false,true,true],false),1),(([true,false,true,true,true,true],false),1),(([false,false,false,true,true,false],false),2),(([false,false,true,false,true,false],false),2),(([true,true,false,true,true,false],false),2),(([true,true,true,false,true,false],false),2),(([true,true,true,true,false,false],false),2),(([true,false,false,false,true,false],false),1),(([true,false,false,true,false,false],false),1),(([true,false,false,true,true,false],false),1),(([true,false,true,false,false,false],false),1),(([true,false,true,false,true,false],false),1),(([true,false,true,true,true,false],false),1)]}
theorem cert36_good:good rows cert36=true:=by decide
theorem cert36_tail:tailLong cert36.tail=true:=by decide
theorem cut36 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,true,false,false,true] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert36 cert36_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert36.tail cert36_tail hv hw] at hh
  simpa [cert36,eval,val] using hh

def cert37:Cert:={goal:=[(([false,true,false,false,true],true),1)],coeffs:=[(35,2),(19,2),(75,1),(43,2),(81,2),(49,2),(69,2),(37,2),(65,2),(57,1),(51,1),(53,1),(55,1),(87,1),(73,1),(41,1),(85,1),(33,2),(79,2),(23,1),(7,1),(47,1)],tail:=[(([false,false,false,false,false,true],true),2),(([false,false,true,true,false,true],true),2),(([true,true,false,false,false,true],true),2),(([true,true,true,true,false,true],true),2),(([false,false,false,true,false,true],true),2),(([false,false,true,false,false,true],true),2),(([false,true,false,false,false,true],true),1),(([false,true,true,true,false,true],true),1),(([true,false,true,true,false,true],true),1),(([true,true,false,true,false,true],true),2),(([true,true,true,false,false,true],true),2),(([false,false,false,true,false,false],true),2),(([false,false,true,false,false,false],true),2),(([true,true,false,true,false,false],true),2),(([true,true,true,false,false,false],true),2),(([true,true,false,false,true,true],true),1),(([true,true,true,true,true,true],true),1),(([false,false,false,false,true,true],true),1),(([false,false,true,true,true,true],true),1),(([false,true,false,true,true,false],true),1),(([false,true,true,false,true,false],true),1),(([false,true,false,false,true,true],true),1),(([false,true,true,true,true,true],true),1),(([false,false,true,true,false,false],true),2),(([false,true,false,false,true,false],true),1),(([false,true,true,true,true,false],true),1),(([false,true,false,true,false,false],true),1),(([false,true,true,false,false,false],true),1),(([true,false,false,false,true,true],true),1),(([true,false,true,true,true,true],true),1),(([false,false,false,true,true,false],true),2),(([false,false,true,false,true,false],true),2),(([true,true,false,true,true,false],true),2),(([true,true,true,false,true,false],true),2),(([true,true,true,true,false,false],true),2),(([true,false,false,false,true,false],true),1),(([true,false,false,true,false,false],true),1),(([true,false,false,true,true,false],true),1),(([true,false,true,false,false,false],true),1),(([true,false,true,false,true,false],true),1),(([true,false,true,true,true,false],true),1)]}
theorem cert37_good:good rows cert37=true:=by decide
theorem cert37_tail:tailLong cert37.tail=true:=by decide
theorem cut37 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,true,false,false,true] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert37 cert37_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert37.tail cert37_tail hv hw] at hh
  simpa [cert37,eval,val] using hh

def cert38:Cert:={goal:=[(([true,true,false,false,true],false),1)],coeffs:=[(10,2),(74,2),(80,1),(68,1),(36,1),(64,1),(52,1),(54,1),(16,1),(40,1),(20,1),(30,1),(46,1),(86,2),(72,2),(42,2),(50,1),(84,2),(32,1),(78,1),(56,1),(48,2)],tail:=[(([false,false,false,false,false,true],false),2),(([false,false,false,false,true,true],false),2),(([false,false,true,true,true,true],false),2),(([true,false,false,false,false,true],false),1),(([true,false,true,true,false,true],false),1),(([false,true,false,false,false,true],false),1),(([false,true,true,true,false,true],false),1),(([false,true,true,true,false,false],false),2),(([false,true,false,true,false,false],false),1),(([false,true,true,false,false,false],false),1),(([true,false,true,true,false,false],false),2),(([true,false,false,true,false,false],false),1),(([true,false,true,false,false,false],false),1),(([true,true,false,true,true,false],false),2),(([true,true,true,false,true,false],false),2),(([false,true,false,false,true,true],false),2),(([false,true,false,true,false,true],false),2),(([false,true,true,false,false,true],false),2),(([false,true,true,true,true,true],false),2),(([false,false,false,true,true,false],false),2),(([false,false,true,false,true,false],false),2),(([false,false,false,false,true,false],false),1),(([false,false,true,true,true,false],false),1),(([true,true,false,false,true,false],false),1),(([true,true,true,true,true,false],false),1),(([true,false,false,false,true,true],false),2),(([true,false,false,true,false,true],false),2),(([true,false,true,false,false,true],false),2),(([true,false,true,true,true,true],false),2),(([true,true,false,false,true,true],false),2),(([true,true,true,true,true,true],false),2)]}
theorem cert38_good:good rows cert38=true:=by decide
theorem cert38_tail:tailLong cert38.tail=true:=by decide
theorem cut38 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,true,false,false,true] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert38 cert38_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert38.tail cert38_tail hv hw] at hh
  simpa [cert38,eval,val] using hh

def cert39:Cert:={goal:=[(([true,true,false,false,true],true),1)],coeffs:=[(11,2),(75,2),(81,1),(69,1),(37,1),(65,1),(53,1),(55,1),(17,1),(41,1),(21,1),(31,1),(47,1),(87,2),(73,2),(43,2),(51,1),(85,2),(33,1),(79,1),(57,1),(49,2)],tail:=[(([false,false,false,false,false,true],true),2),(([false,false,false,false,true,true],true),2),(([false,false,true,true,true,true],true),2),(([true,false,false,false,false,true],true),1),(([true,false,true,true,false,true],true),1),(([false,true,false,false,false,true],true),1),(([false,true,true,true,false,true],true),1),(([false,true,true,true,false,false],true),2),(([false,true,false,true,false,false],true),1),(([false,true,true,false,false,false],true),1),(([true,false,true,true,false,false],true),2),(([true,false,false,true,false,false],true),1),(([true,false,true,false,false,false],true),1),(([true,true,false,true,true,false],true),2),(([true,true,true,false,true,false],true),2),(([false,true,false,false,true,true],true),2),(([false,true,false,true,false,true],true),2),(([false,true,true,false,false,true],true),2),(([false,true,true,true,true,true],true),2),(([false,false,false,true,true,false],true),2),(([false,false,true,false,true,false],true),2),(([false,false,false,false,true,false],true),1),(([false,false,true,true,true,false],true),1),(([true,true,false,false,true,false],true),1),(([true,true,true,true,true,false],true),1),(([true,false,false,false,true,true],true),2),(([true,false,false,true,false,true],true),2),(([true,false,true,false,false,true],true),2),(([true,false,true,true,true,true],true),2),(([true,true,false,false,true,true],true),2),(([true,true,true,true,true,true],true),2)]}
theorem cert39_good:good rows cert39=true:=by decide
theorem cert39_tail:tailLong cert39.tail=true:=by decide
theorem cut39 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,true,false,false,true] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert39 cert39_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert39.tail cert39_tail hv hw] at hh
  simpa [cert39,eval,val] using hh

def cert40:Cert:={goal:=[(([false,false,true,false,true],false),1)],coeffs:=[(12,2),(50,1),(6,2),(82,1),(104,2),(22,1),(66,1),(64,2),(72,2),(78,1),(40,2),(30,2),(46,2),(32,2)],tail:=[(([false,false,false,true,false,true],false),2),(([false,false,true,false,false,true],false),2),(([false,false,true,true,true,true],false),2),(([false,false,false,false,true,true],false),1),(([false,false,false,true,true,false],false),1),(([false,false,true,false,true,false],false),1),(([false,false,true,true,false,false],false),1),(([false,true,false,true,false,false],false),2),(([false,true,true,false,false,false],false),2),(([true,false,false,true,false,false],false),2),(([true,false,true,false,false,false],false),2),(([true,true,true,true,false,false],false),2),(([false,true,false,false,true,false],false),2),(([false,true,true,true,true,false],false),2),(([true,false,false,false,true,false],false),2),(([true,false,true,true,true,false],false),2),(([true,true,false,true,true,false],false),2),(([true,true,true,false,true,false],false),2)]}
theorem cert40_good:good rows cert40=true:=by decide
theorem cert40_tail:tailLong cert40.tail=true:=by decide
theorem cut40 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,false,true,false,true] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert40 cert40_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert40.tail cert40_tail hv hw] at hh
  simpa [cert40,eval,val] using hh


end P036F3EpsilonCert
