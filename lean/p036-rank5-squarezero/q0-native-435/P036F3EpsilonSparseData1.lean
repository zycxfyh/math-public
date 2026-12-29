import P036F3EpsilonSparseRows
set_option maxRecDepth 4096
namespace P036F3EpsilonCert
open P036F3PointwiseCert RankFiveQ1DoubleWord P036F3Epsilon
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W
def cert15:Cert:={goal:=[(([true,true,true,false,false],true),1)],coeffs:=[(9,2),(83,1),(11,1),(51,2),(104,2),(82,2),(22,1),(66,1),(12,1),(64,2),(100,2),(17,1),(21,1),(31,1),(72,2),(78,1),(101,1),(50,2),(65,2),(40,2),(30,2),(46,2),(32,2)],tail:=[(([false,false,false,true,true,true],true),1),(([false,false,false,false,false,true],true),2),(([false,false,false,true,false,true],false),1),(([false,true,true,true,false,false],true),2),(([true,false,true,true,false,false],true),2),(([true,true,false,true,false,false],true),2),(([true,true,true,false,false,false],true),2),(([false,false,true,false,false,false],true),2),(([false,false,false,false,true,true],false),2),(([false,false,true,false,false,true],false),2),(([false,false,true,true,true,true],false),2),(([false,false,true,false,true,false],false),1),(([false,false,true,true,false,false],false),1),(([false,true,false,true,false,false],false),2),(([false,true,true,false,false,false],false),2),(([true,false,false,true,false,false],false),2),(([true,false,true,false,false,false],false),2),(([true,true,true,true,false,false],false),2),(([false,true,false,false,true,false],false),2),(([false,true,true,true,true,false],false),2),(([true,false,false,false,true,false],false),2),(([true,false,true,true,true,false],false),2),(([true,true,false,true,true,false],false),2),(([true,true,true,false,true,false],false),2)]}
theorem cert15_good:good rows cert15=true:=by decide
theorem cert15_tail:tailLong cert15.tail=true:=by decide
theorem cut15 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,true,true,false,false] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert15 cert15_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert15.tail cert15_tail hv hw] at hh
  simpa [cert15,eval,val] using hh

def cert16:Cert:={goal:=[(([false,false,false,true,false],false),1)],coeffs:=[(8,1)],tail:=[(([false,false,false,false,true,false],false),1)]}
theorem cert16_good:good rows cert16=true:=by decide
theorem cert16_tail:tailLong cert16.tail=true:=by decide
theorem cut16 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,false,false,true,false] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert16 cert16_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert16.tail cert16_tail hv hw] at hh
  simpa [cert16,eval,val] using hh

def cert17:Cert:={goal:=[(([false,false,false,true,false],true),1)],coeffs:=[(9,1)],tail:=[(([false,false,false,false,true,false],true),1)]}
theorem cert17_good:good rows cert17=true:=by decide
theorem cert17_tail:tailLong cert17.tail=true:=by decide
theorem cut17 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,false,false,true,false] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert17 cert17_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert17.tail cert17_tail hv hw] at hh
  simpa [cert17,eval,val] using hh

def cert18:Cert:={goal:=[(([true,false,false,true,false],false),1)],coeffs:=[(12,1),(32,2),(72,2),(68,1),(78,2),(34,1),(74,1),(66,2),(52,2),(42,2),(18,1),(40,2),(80,1),(84,2),(82,1),(56,2),(36,1),(6,2),(30,2),(54,1),(46,1),(48,1)],tail:=[(([false,false,false,true,true,false],false),2),(([false,false,true,false,true,false],false),2),(([false,true,false,false,true,false],false),2),(([false,true,true,true,true,false],false),2),(([false,false,true,true,false,false],false),1),(([false,false,false,true,false,true],false),2),(([false,false,true,false,false,true],false),2),(([false,true,false,false,false,true],false),2),(([false,true,true,true,false,true],false),2),(([false,true,false,true,true,false],false),2),(([false,true,true,false,true,false],false),2),(([true,false,false,true,true,false],false),2),(([true,false,true,false,true,false],false),2),(([false,false,false,false,false,true],false),1),(([false,false,true,true,false,true],false),1),(([true,false,false,false,true,false],false),2),(([true,false,true,true,false,true],false),2),(([true,false,true,true,true,false],false),2),(([false,false,false,true,false,false],false),1),(([false,false,true,false,false,false],false),1),(([false,false,false,false,true,true],false),1),(([false,true,false,false,true,true],false),2),(([false,true,true,true,true,true],false),2),(([true,false,false,false,true,true],false),2),(([true,false,true,true,true,true],false),2),(([true,true,false,false,true,true],false),2),(([true,true,true,true,true,true],false),2),(([false,true,false,true,false,false],false),1),(([false,true,true,false,false,false],false),1),(([true,false,false,true,false,false],false),1),(([true,false,true,false,false,false],false),1),(([true,true,false,true,false,false],false),1),(([true,true,false,true,true,false],false),1),(([true,true,true,false,false,false],false),1),(([true,true,true,false,true,false],false),1),(([true,true,false,false,false,true],false),1),(([true,true,false,true,false,true],false),1),(([true,true,true,false,false,true],false),1),(([true,true,true,true,false,true],false),1)]}
theorem cert18_good:good rows cert18=true:=by decide
theorem cert18_tail:tailLong cert18.tail=true:=by decide
theorem cut18 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,false,false,true,false] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert18 cert18_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert18.tail cert18_tail hv hw] at hh
  simpa [cert18,eval,val] using hh

def cert19:Cert:={goal:=[(([true,false,false,true,false],true),1)],coeffs:=[(13,1),(33,2),(73,2),(69,1),(79,2),(35,1),(75,1),(67,2),(53,2),(43,2),(19,1),(41,2),(81,1),(85,2),(83,1),(57,2),(37,1),(7,2),(31,2),(55,1),(47,1),(49,1)],tail:=[(([false,false,false,true,true,false],true),2),(([false,false,true,false,true,false],true),2),(([false,true,false,false,true,false],true),2),(([false,true,true,true,true,false],true),2),(([false,false,true,true,false,false],true),1),(([false,false,false,true,false,true],true),2),(([false,false,true,false,false,true],true),2),(([false,true,false,false,false,true],true),2),(([false,true,true,true,false,true],true),2),(([false,true,false,true,true,false],true),2),(([false,true,true,false,true,false],true),2),(([true,false,false,true,true,false],true),2),(([true,false,true,false,true,false],true),2),(([false,false,false,false,false,true],true),1),(([false,false,true,true,false,true],true),1),(([true,false,false,false,true,false],true),2),(([true,false,true,true,false,true],true),2),(([true,false,true,true,true,false],true),2),(([false,false,false,true,false,false],true),1),(([false,false,true,false,false,false],true),1),(([false,false,false,false,true,true],true),1),(([false,true,false,false,true,true],true),2),(([false,true,true,true,true,true],true),2),(([true,false,false,false,true,true],true),2),(([true,false,true,true,true,true],true),2),(([true,true,false,false,true,true],true),2),(([true,true,true,true,true,true],true),2),(([false,true,false,true,false,false],true),1),(([false,true,true,false,false,false],true),1),(([true,false,false,true,false,false],true),1),(([true,false,true,false,false,false],true),1),(([true,true,false,true,false,false],true),1),(([true,true,false,true,true,false],true),1),(([true,true,true,false,false,false],true),1),(([true,true,true,false,true,false],true),1),(([true,true,false,false,false,true],true),1),(([true,true,false,true,false,true],true),1),(([true,true,true,false,false,true],true),1),(([true,true,true,true,false,true],true),1)]}
theorem cert19_good:good rows cert19=true:=by decide
theorem cert19_tail:tailLong cert19.tail=true:=by decide
theorem cut19 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,false,false,true,false] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert19 cert19_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert19.tail cert19_tail hv hw] at hh
  simpa [cert19,eval,val] using hh

def cert20:Cert:={goal:=[(([false,true,false,true,false],false),1)],coeffs:=[(12,2),(34,2),(18,2),(68,2),(74,2),(42,1),(52,1),(46,1),(80,2),(64,2),(84,1),(32,2),(82,2),(78,2),(56,1),(6,2),(36,2),(22,1),(54,2),(48,2)],tail:=[(([false,false,false,true,false,true],false),1),(([false,false,true,false,false,true],false),1),(([false,true,false,false,false,true],false),1),(([false,true,true,true,false,true],false),1),(([false,false,false,false,false,true],false),2),(([false,false,true,true,false,true],false),2),(([true,true,false,true,false,false],false),2),(([true,true,true,false,false,false],false),2),(([false,false,false,true,false,false],false),2),(([false,false,true,false,false,false],false),2),(([false,false,true,true,false,false],false),1),(([false,true,false,true,false,false],false),1),(([false,true,true,false,false,false],false),1),(([true,false,true,true,false,true],false),1),(([false,false,false,true,true,false],false),1),(([false,false,true,false,true,false],false),1),(([false,true,false,false,true,false],false),1),(([false,true,false,true,true,false],false),1),(([false,true,true,false,true,false],false),1),(([false,true,true,true,true,false],false),1),(([true,false,false,true,true,false],false),1),(([true,false,true,false,true,false],false),1),(([true,false,false,false,true,false],false),1),(([true,false,false,true,false,false],false),1),(([true,false,true,false,false,false],false),1),(([true,false,true,true,true,false],false),1),(([true,true,false,true,true,false],false),2),(([true,true,true,false,true,false],false),2),(([true,true,true,true,false,false],false),2),(([false,false,false,false,true,true],false),2),(([false,true,false,false,true,true],false),1),(([false,true,true,true,true,true],false),1),(([true,false,false,false,true,true],false),1),(([true,false,true,true,true,true],false),1),(([true,true,false,false,true,true],false),1),(([true,true,true,true,true,true],false),1),(([true,true,false,false,false,true],false),2),(([true,true,false,true,false,true],false),2),(([true,true,true,false,false,true],false),2),(([true,true,true,true,false,true],false),2)]}
theorem cert20_good:good rows cert20=true:=by decide
theorem cert20_tail:tailLong cert20.tail=true:=by decide
theorem cut20 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,true,false,true,false] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert20 cert20_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert20.tail cert20_tail hv hw] at hh
  simpa [cert20,eval,val] using hh

def cert21:Cert:={goal:=[(([false,true,false,true,false],true),1)],coeffs:=[(13,2),(35,2),(19,2),(69,2),(75,2),(43,1),(53,1),(47,1),(81,2),(65,2),(85,1),(33,2),(83,2),(79,2),(57,1),(7,2),(37,2),(23,1),(55,2),(49,2)],tail:=[(([false,false,false,true,false,true],true),1),(([false,false,true,false,false,true],true),1),(([false,true,false,false,false,true],true),1),(([false,true,true,true,false,true],true),1),(([false,false,false,false,false,true],true),2),(([false,false,true,true,false,true],true),2),(([true,true,false,true,false,false],true),2),(([true,true,true,false,false,false],true),2),(([false,false,false,true,false,false],true),2),(([false,false,true,false,false,false],true),2),(([false,false,true,true,false,false],true),1),(([false,true,false,true,false,false],true),1),(([false,true,true,false,false,false],true),1),(([true,false,true,true,false,true],true),1),(([false,false,false,true,true,false],true),1),(([false,false,true,false,true,false],true),1),(([false,true,false,false,true,false],true),1),(([false,true,false,true,true,false],true),1),(([false,true,true,false,true,false],true),1),(([false,true,true,true,true,false],true),1),(([true,false,false,true,true,false],true),1),(([true,false,true,false,true,false],true),1),(([true,false,false,false,true,false],true),1),(([true,false,false,true,false,false],true),1),(([true,false,true,false,false,false],true),1),(([true,false,true,true,true,false],true),1),(([true,true,false,true,true,false],true),2),(([true,true,true,false,true,false],true),2),(([true,true,true,true,false,false],true),2),(([false,false,false,false,true,true],true),2),(([false,true,false,false,true,true],true),1),(([false,true,true,true,true,true],true),1),(([true,false,false,false,true,true],true),1),(([true,false,true,true,true,true],true),1),(([true,true,false,false,true,true],true),1),(([true,true,true,true,true,true],true),1),(([true,true,false,false,false,true],true),2),(([true,true,false,true,false,true],true),2),(([true,true,true,false,false,true],true),2),(([true,true,true,true,false,true],true),2)]}
theorem cert21_good:good rows cert21=true:=by decide
theorem cert21_tail:tailLong cert21.tail=true:=by decide
theorem cut21 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,true,false,true,false] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert21 cert21_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert21.tail cert21_tail hv hw] at hh
  simpa [cert21,eval,val] using hh

def cert22:Cert:={goal:=[(([true,true,false,true,false],false),1)],coeffs:=[(64,1),(8,2),(72,1),(78,2),(32,1),(66,1),(16,1),(20,1),(46,2),(40,2),(30,2)],tail:=[(([false,false,false,false,true,false],false),2),(([false,false,false,true,false,false],false),2),(([false,false,true,false,false,false],false),2),(([false,true,true,true,false,false],false),2),(([true,false,true,true,false,false],false),2),(([true,true,false,true,false,false],false),2),(([true,true,true,false,false,false],false),2)]}
theorem cert22_good:good rows cert22=true:=by decide
theorem cert22_tail:tailLong cert22.tail=true:=by decide
theorem cut22 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,true,false,true,false] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert22 cert22_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert22.tail cert22_tail hv hw] at hh
  simpa [cert22,eval,val] using hh

def cert23:Cert:={goal:=[(([true,true,false,true,false],true),1)],coeffs:=[(65,1),(9,2),(73,1),(79,2),(33,1),(67,1),(17,1),(21,1),(47,2),(41,2),(31,2)],tail:=[(([false,false,false,false,true,false],true),2),(([false,false,false,true,false,false],true),2),(([false,false,true,false,false,false],true),2),(([false,true,true,true,false,false],true),2),(([true,false,true,true,false,false],true),2),(([true,true,false,true,false,false],true),2),(([true,true,true,false,false,false],true),2)]}
theorem cert23_good:good rows cert23=true:=by decide
theorem cert23_tail:tailLong cert23.tail=true:=by decide
theorem cut23 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,true,false,true,false] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert23 cert23_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert23.tail cert23_tail hv hw] at hh
  simpa [cert23,eval,val] using hh

def cert24:Cert:={goal:=[(([false,false,true,true,false],false),1)],coeffs:=[(6,1),(104,2),(22,1),(66,1),(64,2),(72,2),(78,1),(40,2),(30,2),(46,2),(32,2)],tail:=[(([false,false,true,true,false,false],false),2),(([false,true,false,true,false,false],false),2),(([false,true,true,false,false,false],false),2),(([true,false,false,true,false,false],false),2),(([true,false,true,false,false,false],false),2),(([true,true,true,true,false,false],false),2),(([false,false,false,true,true,false],false),2),(([false,false,true,false,true,false],false),2),(([false,true,false,false,true,false],false),2),(([false,true,true,true,true,false],false),2),(([true,false,false,false,true,false],false),2),(([true,false,true,true,true,false],false),2),(([true,true,false,true,true,false],false),2),(([true,true,true,false,true,false],false),2)]}
theorem cert24_good:good rows cert24=true:=by decide
theorem cert24_tail:tailLong cert24.tail=true:=by decide
theorem cut24 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,false,true,true,false] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert24 cert24_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert24.tail cert24_tail hv hw] at hh
  simpa [cert24,eval,val] using hh

def cert25:Cert:={goal:=[(([false,false,true,true,false],true),1)],coeffs:=[(7,1),(105,2),(33,2),(23,1),(67,1),(31,2),(65,2),(41,2),(47,2),(73,2),(79,1)],tail:=[(([false,false,false,true,true,false],true),2),(([false,false,true,false,true,false],true),2),(([false,false,true,true,false,false],true),2),(([false,true,false,false,true,false],true),2),(([false,true,false,true,false,false],true),2),(([false,true,true,false,false,false],true),2),(([false,true,true,true,true,false],true),2),(([true,false,false,false,true,false],true),2),(([true,false,false,true,false,false],true),2),(([true,false,true,false,false,false],true),2),(([true,false,true,true,true,false],true),2),(([true,true,false,true,true,false],true),2),(([true,true,true,false,true,false],true),2),(([true,true,true,true,false,false],true),2)]}
theorem cert25_good:good rows cert25=true:=by decide
theorem cert25_tail:tailLong cert25.tail=true:=by decide
theorem cut25 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,false,true,true,false] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert25 cert25_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert25.tail cert25_tail hv hw] at hh
  simpa [cert25,eval,val] using hh

def cert26:Cert:={goal:=[(([true,false,true,true,false],false),1)],coeffs:=[(32,2),(10,1),(30,2),(82,1),(78,2),(66,2),(64,1),(50,2),(46,2),(105,2),(83,2),(33,2),(23,1),(67,1),(13,1),(31,2),(51,2),(65,2),(101,2),(16,1),(40,1),(41,2),(47,2),(100,2),(72,2),(73,2),(79,1)],tail:=[(([false,false,false,true,true,true],false),1),(([false,false,false,false,false,true],false),2),(([false,false,true,false,false,false],false),2),(([false,false,true,true,true,false],false),2),(([true,false,false,true,true,false],false),2),(([true,false,true,false,true,false],false),2),(([true,false,true,true,false,false],false),2),(([true,true,false,false,true,false],false),2),(([true,true,false,true,false,false],false),2),(([true,true,true,false,false,false],false),2),(([true,true,true,true,true,false],false),2),(([false,false,false,true,false,true],true),1),(([false,false,false,false,true,true],true),2),(([false,false,true,false,true,true],false),2),(([false,false,true,true,false,true],false),2),(([false,false,false,false,true,false],false),1),(([false,false,false,true,false,false],false),1),(([false,false,true,false,true,false],true),2),(([false,false,true,true,false,false],true),2),(([false,true,false,false,true,false],true),2),(([false,true,false,true,false,false],true),2),(([false,true,true,false,false,false],true),2),(([false,true,true,true,true,false],true),2),(([true,false,false,false,true,false],true),2),(([true,false,false,true,false,false],true),2),(([true,false,true,false,false,false],true),2),(([true,false,true,true,true,false],true),2),(([true,true,false,true,true,false],true),2),(([true,true,true,false,true,false],true),2),(([true,true,true,true,false,false],true),2)]}
theorem cert26_good:good rows cert26=true:=by decide
theorem cert26_tail:tailLong cert26.tail=true:=by decide
theorem cut26 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,false,true,true,false] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert26 cert26_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert26.tail cert26_tail hv hw] at hh
  simpa [cert26,eval,val] using hh


end P036F3EpsilonCert
