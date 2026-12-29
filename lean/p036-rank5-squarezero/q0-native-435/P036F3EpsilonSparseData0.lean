import P036F3EpsilonSparseRows
set_option maxRecDepth 4096
namespace P036F3EpsilonCert
open P036F3PointwiseCert RankFiveQ1DoubleWord P036F3Epsilon
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W
def cert0:Cert:={goal:=[(([false,false,false,false,false],false),1)],coeffs:=[(6,1)],tail:=[(([false,false,false,false,false,false],false),1)]}
theorem cert0_good:good rows cert0=true:=by decide
theorem cert0_tail:tailLong cert0.tail=true:=by decide
theorem cut0 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,false,false,false,false] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert0 cert0_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert0.tail cert0_tail hv hw] at hh
  simpa [cert0,eval,val] using hh

def cert1:Cert:={goal:=[(([false,false,false,false,false],true),1)],coeffs:=[(7,1)],tail:=[(([false,false,false,false,false,false],true),1)]}
theorem cert1_good:good rows cert1=true:=by decide
theorem cert1_tail:tailLong cert1.tail=true:=by decide
theorem cut1 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,false,false,false,false] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert1 cert1_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert1.tail cert1_tail hv hw] at hh
  simpa [cert1,eval,val] using hh

def cert2:Cert:={goal:=[(([true,false,false,false,false],false),1)],coeffs:=[(16,1)],tail:=[(([true,false,false,false,false,false],false),1)]}
theorem cert2_good:good rows cert2=true:=by decide
theorem cert2_tail:tailLong cert2.tail=true:=by decide
theorem cut2 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,false,false,false,false] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert2 cert2_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert2.tail cert2_tail hv hw] at hh
  simpa [cert2,eval,val] using hh

def cert3:Cert:={goal:=[(([true,false,false,false,false],true),1)],coeffs:=[(17,1)],tail:=[(([true,false,false,false,false,false],true),1)]}
theorem cert3_good:good rows cert3=true:=by decide
theorem cert3_tail:tailLong cert3.tail=true:=by decide
theorem cut3 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,false,false,false,false] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert3 cert3_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert3.tail cert3_tail hv hw] at hh
  simpa [cert3,eval,val] using hh

def cert4:Cert:={goal:=[(([false,true,false,false,false],false),1)],coeffs:=[(20,1)],tail:=[(([false,true,false,false,false,false],false),1)]}
theorem cert4_good:good rows cert4=true:=by decide
theorem cert4_tail:tailLong cert4.tail=true:=by decide
theorem cut4 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,true,false,false,false] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert4 cert4_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert4.tail cert4_tail hv hw] at hh
  simpa [cert4,eval,val] using hh

def cert5:Cert:={goal:=[(([false,true,false,false,false],true),1)],coeffs:=[(21,1)],tail:=[(([false,true,false,false,false,false],true),1)]}
theorem cert5_good:good rows cert5=true:=by decide
theorem cert5_tail:tailLong cert5.tail=true:=by decide
theorem cut5 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,true,false,false,false] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert5 cert5_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert5.tail cert5_tail hv hw] at hh
  simpa [cert5,eval,val] using hh

def cert6:Cert:={goal:=[(([true,true,false,false,false],false),1)],coeffs:=[(22,1)],tail:=[(([true,true,false,false,false,false],false),1)]}
theorem cert6_good:good rows cert6=true:=by decide
theorem cert6_tail:tailLong cert6.tail=true:=by decide
theorem cut6 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,true,false,false,false] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert6 cert6_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert6.tail cert6_tail hv hw] at hh
  simpa [cert6,eval,val] using hh

def cert7:Cert:={goal:=[(([true,true,false,false,false],true),1)],coeffs:=[(23,1)],tail:=[(([true,true,false,false,false,false],true),1)]}
theorem cert7_good:good rows cert7=true:=by decide
theorem cert7_tail:tailLong cert7.tail=true:=by decide
theorem cut7 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,true,false,false,false] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert7 cert7_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert7.tail cert7_tail hv hw] at hh
  simpa [cert7,eval,val] using hh

def cert8:Cert:={goal:=[(([false,false,true,false,false],false),1)],coeffs:=[(8,1),(82,2),(10,2),(50,1),(105,1),(83,1),(33,1),(23,2),(67,2),(13,2),(31,1),(51,1),(65,1),(101,1),(41,1),(47,1),(100,1),(73,1),(79,2)],tail:=[(([false,false,false,true,false,false],false),2),(([false,false,false,true,true,true],false),2),(([false,false,false,false,false,true],false),1),(([false,false,false,true,false,true],true),2),(([false,false,false,false,true,true],true),1),(([false,false,true,false,false,false],false),1),(([false,false,true,false,true,true],false),1),(([false,false,true,true,false,true],false),1),(([false,false,true,true,true,false],false),1),(([false,false,true,false,true,false],true),1),(([false,false,true,true,false,false],true),1),(([false,true,false,false,true,false],true),1),(([false,true,false,true,false,false],true),1),(([false,true,true,false,false,false],true),1),(([false,true,true,true,true,false],true),1),(([true,false,false,false,true,false],true),1),(([true,false,false,true,false,false],true),1),(([true,false,true,false,false,false],true),1),(([true,false,true,true,true,false],true),1),(([true,true,false,true,true,false],true),1),(([true,true,true,false,true,false],true),1),(([true,true,true,true,false,false],true),1)]}
theorem cert8_good:good rows cert8=true:=by decide
theorem cert8_tail:tailLong cert8.tail=true:=by decide
theorem cut8 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,false,true,false,false] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert8 cert8_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert8.tail cert8_tail hv hw] at hh
  simpa [cert8,eval,val] using hh

def cert9:Cert:={goal:=[(([false,false,true,false,false],true),1)],coeffs:=[(9,1),(83,2),(11,2),(51,1),(104,1),(82,1),(22,2),(66,2),(12,2),(64,1),(100,1),(72,1),(78,2),(101,2),(50,1),(40,1),(30,1),(46,1),(32,1)],tail:=[(([false,false,false,true,false,false],true),2),(([false,false,false,true,true,true],true),2),(([false,false,false,false,false,true],true),1),(([false,false,false,true,false,true],false),2),(([false,false,false,false,true,true],false),1),(([false,false,true,false,false,true],false),1),(([false,false,true,true,true,true],false),1),(([false,false,true,false,true,false],false),2),(([false,false,true,true,false,false],false),2),(([false,true,false,true,false,false],false),1),(([false,true,true,false,false,false],false),1),(([true,false,false,true,false,false],false),1),(([true,false,true,false,false,false],false),1),(([true,true,true,true,false,false],false),1),(([false,true,false,false,true,false],false),1),(([false,true,true,true,true,false],false),1),(([true,false,false,false,true,false],false),1),(([true,false,true,true,true,false],false),1),(([true,true,false,true,true,false],false),1),(([true,true,true,false,true,false],false),1)]}
theorem cert9_good:good rows cert9=true:=by decide
theorem cert9_tail:tailLong cert9.tail=true:=by decide
theorem cut9 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,false,true,false,false] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert9 cert9_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert9.tail cert9_tail hv hw] at hh
  simpa [cert9,eval,val] using hh

def cert10:Cert:={goal:=[(([true,false,true,false,false],false),1)],coeffs:=[(30,2),(74,1),(6,2),(12,1),(40,2),(18,1),(52,2),(48,1),(84,2),(32,2),(56,2),(36,1),(80,1),(68,1),(34,1),(42,2),(54,1),(72,2),(104,1),(82,1),(22,2),(66,2)],tail:=[(([false,false,false,true,false,false],false),1),(([false,false,true,false,false,false],false),1),(([false,true,false,true,false,false],false),1),(([false,true,true,false,false,false],false),1),(([true,false,false,true,false,false],false),2),(([true,false,true,false,false,false],false),2),(([true,true,false,true,false,false],false),1),(([true,true,true,false,false,false],false),1),(([true,true,true,true,false,false],false),1),(([false,false,false,true,false,true],false),2),(([false,false,true,false,false,true],false),2),(([false,true,false,false,false,true],false),2),(([false,true,false,false,true,true],false),2),(([false,true,true,true,false,true],false),2),(([false,true,true,true,true,true],false),2),(([false,true,false,false,true,false],false),2),(([false,true,true,true,true,false],false),2),(([true,false,true,true,false,true],false),2),(([true,true,false,true,true,false],false),2),(([true,true,true,false,true,false],false),2),(([true,true,false,false,true,true],false),2),(([true,true,true,true,true,true],false),2),(([true,false,false,false,true,true],false),2),(([true,false,true,true,true,true],false),2),(([true,true,false,false,false,true],false),1),(([true,true,false,true,false,true],false),1),(([true,true,true,false,false,true],false),1),(([true,true,true,true,false,true],false),1),(([false,false,false,false,false,true],false),1),(([false,false,true,true,false,true],false),1),(([false,false,false,false,true,true],false),1),(([false,false,false,true,true,false],false),2),(([false,false,true,false,true,false],false),2),(([false,false,true,true,false,false],false),1),(([false,true,false,true,true,false],false),2),(([false,true,true,false,true,false],false),2),(([true,false,false,true,true,false],false),2),(([true,false,true,false,true,false],false),2)]}
theorem cert10_good:good rows cert10=true:=by decide
theorem cert10_tail:tailLong cert10.tail=true:=by decide
theorem cut10 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,false,true,false,false] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert10 cert10_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert10.tail cert10_tail hv hw] at hh
  simpa [cert10,eval,val] using hh

def cert11:Cert:={goal:=[(([true,false,true,false,false],true),1)],coeffs:=[(55,1),(31,2),(73,2),(75,1),(7,2),(13,1),(41,2),(43,2),(57,2),(19,1),(81,1),(69,1),(35,1),(37,1),(53,2),(49,1),(85,2),(33,2),(105,1),(83,1),(23,2),(67,2)],tail:=[(([false,true,false,false,true,true],true),2),(([false,true,true,true,true,true],true),2),(([true,false,false,true,false,false],true),2),(([true,false,true,false,false,false],true),2),(([true,true,false,true,false,false],true),1),(([true,true,true,false,false,false],true),1),(([true,true,true,true,false,false],true),1),(([false,true,false,true,false,false],true),1),(([false,true,true,false,false,false],true),1),(([false,false,false,true,false,false],true),1),(([false,false,true,false,false,false],true),1),(([false,true,false,false,true,false],true),2),(([false,true,true,true,true,false],true),2),(([false,true,false,false,false,true],true),2),(([false,true,true,true,false,true],true),2),(([true,true,false,true,true,false],true),2),(([true,true,true,false,true,false],true),2),(([false,false,false,false,false,true],true),1),(([false,false,true,true,false,true],true),1),(([false,false,false,true,false,true],true),2),(([false,false,true,false,false,true],true),2),(([true,true,false,false,true,true],true),2),(([true,true,true,true,true,true],true),2),(([true,false,true,true,false,true],true),2),(([true,true,false,false,false,true],true),1),(([true,true,false,true,false,true],true),1),(([true,true,true,false,false,true],true),1),(([true,true,true,true,false,true],true),1),(([true,false,false,false,true,true],true),2),(([true,false,true,true,true,true],true),2),(([false,false,false,false,true,true],true),1),(([false,false,false,true,true,false],true),2),(([false,false,true,false,true,false],true),2),(([false,false,true,true,false,false],true),1),(([false,true,false,true,true,false],true),2),(([false,true,true,false,true,false],true),2),(([true,false,false,true,true,false],true),2),(([true,false,true,false,true,false],true),2)]}
theorem cert11_good:good rows cert11=true:=by decide
theorem cert11_tail:tailLong cert11.tail=true:=by decide
theorem cut11 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,false,true,false,false] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert11 cert11_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert11.tail cert11_tail hv hw] at hh
  simpa [cert11,eval,val] using hh

def cert12:Cert:={goal:=[(([false,true,true,false,false],false),1)],coeffs:=[(40,1),(74,2),(12,2),(6,2),(22,2),(18,2),(52,1),(48,2),(84,1),(32,1),(56,1),(36,2),(64,1),(80,2),(68,2),(34,2),(42,1),(54,2),(72,1),(104,2),(82,2),(66,1),(30,2)],tail:=[(([false,true,false,false,true,false],false),1),(([false,true,false,true,false,false],false),1),(([false,true,true,false,false,false],false),1),(([false,true,true,true,true,false],false),1),(([false,false,false,true,false,true],false),1),(([false,false,true,false,false,true],false),1),(([false,true,false,false,false,true],false),1),(([false,true,false,false,true,true],false),1),(([false,true,true,true,false,true],false),1),(([false,true,true,true,true,true],false),1),(([true,false,true,true,false,true],false),1),(([true,true,false,true,true,false],false),1),(([true,true,true,false,true,false],false),1),(([true,true,true,true,false,false],false),1),(([true,true,false,false,true,true],false),1),(([true,true,true,true,true,true],false),1),(([true,false,false,false,true,true],false),1),(([true,false,true,true,true,true],false),1),(([true,true,false,false,false,true],false),2),(([true,true,false,true,false,true],false),2),(([true,true,true,false,false,true],false),2),(([true,true,true,true,false,true],false),2),(([false,false,false,false,false,true],false),2),(([false,false,true,true,false,true],false),2),(([false,false,false,false,true,true],false),2),(([false,false,false,true,true,false],false),1),(([false,false,true,false,true,false],false),1),(([false,false,true,true,false,false],false),1),(([false,true,false,true,true,false],false),1),(([false,true,true,false,true,false],false),1),(([true,false,false,true,true,false],false),1),(([true,false,true,false,true,false],false),1),(([false,false,false,true,false,false],false),2),(([false,false,true,false,false,false],false),2),(([true,true,false,true,false,false],false),2),(([true,true,true,false,false,false],false),2)]}
theorem cert12_good:good rows cert12=true:=by decide
theorem cert12_tail:tailLong cert12.tail=true:=by decide
theorem cut12 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,true,true,false,false] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert12 cert12_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert12.tail cert12_tail hv hw] at hh
  simpa [cert12,eval,val] using hh

def cert13:Cert:={goal:=[(([false,true,true,false,false],true),1)],coeffs:=[(43,1),(41,1),(73,1),(75,2),(13,2),(55,2),(7,2),(65,1),(57,1),(19,2),(81,2),(69,2),(35,2),(37,2),(23,2),(53,1),(49,2),(85,1),(33,1),(105,2),(83,2),(67,1),(31,2)],tail:=[(([false,true,false,false,false,true],true),1),(([false,true,true,true,false,true],true),1),(([false,true,false,false,true,false],true),1),(([false,true,false,true,false,false],true),1),(([false,true,true,false,false,false],true),1),(([false,true,true,true,true,false],true),1),(([false,true,false,false,true,true],true),1),(([false,true,true,true,true,true],true),1),(([true,true,true,true,false,false],true),1),(([true,true,false,true,true,false],true),1),(([true,true,true,false,true,false],true),1),(([false,false,false,false,false,true],true),2),(([false,false,true,true,false,true],true),2),(([false,false,false,true,false,true],true),1),(([false,false,true,false,false,true],true),1),(([true,true,false,false,true,true],true),1),(([true,true,true,true,true,true],true),1),(([true,false,true,true,false,true],true),1),(([true,true,false,false,false,true],true),2),(([true,true,false,true,false,true],true),2),(([true,true,true,false,false,true],true),2),(([true,true,true,true,false,true],true),2),(([true,false,false,false,true,true],true),1),(([true,false,true,true,true,true],true),1),(([false,false,false,false,true,true],true),2),(([false,false,false,true,true,false],true),1),(([false,false,true,false,true,false],true),1),(([false,false,true,true,false,false],true),1),(([false,true,false,true,true,false],true),1),(([false,true,true,false,true,false],true),1),(([true,false,false,true,true,false],true),1),(([true,false,true,false,true,false],true),1),(([false,false,false,true,false,false],true),2),(([false,false,true,false,false,false],true),2),(([true,true,false,true,false,false],true),2),(([true,true,true,false,false,false],true),2)]}
theorem cert13_good:good rows cert13=true:=by decide
theorem cert13_tail:tailLong cert13.tail=true:=by decide
theorem cut13 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,true,true,false,false] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert13 cert13_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert13.tail cert13_tail hv hw] at hh
  simpa [cert13,eval,val] using hh

def cert14:Cert:={goal:=[(([true,true,true,false,false],false),1)],coeffs:=[(8,2),(82,1),(10,1),(50,2),(105,2),(83,2),(33,2),(23,1),(67,1),(13,1),(31,2),(51,2),(65,2),(101,2),(64,2),(16,1),(20,1),(30,1),(41,2),(47,2),(100,2),(73,2),(79,1)],tail:=[(([false,false,false,true,true,true],false),1),(([false,false,false,false,false,true],false),2),(([false,false,false,true,false,true],true),1),(([false,false,false,false,true,true],true),2),(([false,false,true,false,false,false],false),1),(([false,true,true,true,false,false],false),2),(([true,false,true,true,false,false],false),2),(([true,true,false,true,false,false],false),2),(([true,true,true,false,false,false],false),2),(([false,false,true,false,true,true],false),2),(([false,false,true,true,false,true],false),2),(([false,false,true,true,true,false],false),2),(([false,false,true,false,true,false],true),2),(([false,false,true,true,false,false],true),2),(([false,true,false,false,true,false],true),2),(([false,true,false,true,false,false],true),2),(([false,true,true,false,false,false],true),2),(([false,true,true,true,true,false],true),2),(([true,false,false,false,true,false],true),2),(([true,false,false,true,false,false],true),2),(([true,false,true,false,false,false],true),2),(([true,false,true,true,true,false],true),2),(([true,true,false,true,true,false],true),2),(([true,true,true,false,true,false],true),2),(([true,true,true,true,false,false],true),2)]}
theorem cert14_good:good rows cert14=true:=by decide
theorem cert14_tail:tailLong cert14.tail=true:=by decide
theorem cut14 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [true,true,true,false,false] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert14 cert14_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert14.tail cert14_tail hv hw] at hh
  simpa [cert14,eval,val] using hh


end P036F3EpsilonCert
