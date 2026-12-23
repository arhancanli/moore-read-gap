/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MREnt4_2
import MRBlocks4
import MREntry4
/-! Control: one total of the certificate and one number of the final comparison are changed by 1. Both statements are false, and Lean must refuse both.
The unchanged statements are `ent4_2_1` in `generated/MREnt4_2.lean` and `fin4_2` in `generated/MREFin4_2.lean`. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 2000
open MooreReadGap.Cert
theorem planted_total : blkOK fs4_2_1 blk4_2 (tot4_2_1 + 1) bt4_2_1 = true := by decide +kernel
theorem planted_target : finOK blk4_2 ([(fs4_2_0, tot4_2_0, bt4_2_0), (fs4_2_1, tot4_2_1, bt4_2_1)].map fun q => q.2.1).sum
    ([(fs4_2_0, tot4_2_0, bt4_2_0), (fs4_2_1, tot4_2_1, bt4_2_1)].map fun q => q.2.2).sum
    (84464998655098700453379463996663570077325356271206885776918717203501547520001) 0 1 225336039893057117135752725869624836737658123065969102476161393738383360000 M4_2 = true := by decide +kernel
