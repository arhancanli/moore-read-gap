/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SanityC

/-! Prints the definitions on which the theorem rests, the statements and the axioms. The output must be the file `statements.txt`. -/

set_option pp.funBinderTypes true
open MooreReadGap MooreReadGap.Cert
#print Pl
#print dP
#print aP
#print cP
#print cs
#print conv
#print D3
#print TP
#print TPd
#print cw
#print Lad.Cx
#print HK
#print nrm
#print ipF
#print ipP
#print WtP
#check @plane_gap
#check @plane_no_eigenvalue
#check @HK_ext
#check @HK_symm
#check @F1_certificate
#check @squares_eq
#check @Sanity.HK_x3
#check @Sanity.HK_u43
#check @Sanity.HK_mr4
#check @Sanity.mr4_ne
#check @Sanity.gap_above_eight_ninths_false
#check @Sanity.gap_all
#check @Sanity.gap_complex
#check @Sanity.best_constant
#print axioms plane_gap
#print axioms plane_no_eigenvalue
#print axioms F1_certificate
#print axioms squares_eq
#print axioms Sanity.HK_x3
#print axioms Sanity.HK_u43
#print axioms Sanity.HK_mr4
#print axioms Sanity.mr4_ne
#print axioms Sanity.gap_above_eight_ninths_false
#print axioms Sanity.gap_all
#print axioms Sanity.gap_complex
