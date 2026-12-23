import MREntry4
import MREGramOK

/-! Generated: all families are well formed and their Gram matrices are the listed ones. -/

set_option maxRecDepth 1000000
namespace MooreReadGap.Cert

theorem fams_ok : ∀ p ∈ fams, (gOK p && p.1.wf) = true :=
  List.forall_mem_cons.mpr ⟨gram0, List.forall_mem_cons.mpr ⟨gram1, List.forall_mem_cons.mpr ⟨gram2, List.forall_mem_cons.mpr ⟨gram3, List.forall_mem_cons.mpr ⟨gram4, List.forall_mem_cons.mpr ⟨gram5, List.forall_mem_cons.mpr ⟨gram6, List.forall_mem_cons.mpr ⟨gram7, List.forall_mem_cons.mpr ⟨gram8, List.forall_mem_cons.mpr ⟨gram9, List.forall_mem_cons.mpr ⟨gram10, List.forall_mem_cons.mpr ⟨gram11, List.forall_mem_cons.mpr ⟨gram12, List.forall_mem_cons.mpr ⟨gram13, List.forall_mem_cons.mpr ⟨gram14, List.forall_mem_cons.mpr ⟨gram15, List.forall_mem_cons.mpr ⟨gram16, List.forall_mem_cons.mpr ⟨gram17, List.forall_mem_cons.mpr ⟨gram18, List.forall_mem_cons.mpr ⟨gram19, List.forall_mem_cons.mpr ⟨gram20, List.forall_mem_cons.mpr ⟨gram21, List.forall_mem_cons.mpr ⟨gram22, List.forall_mem_cons.mpr ⟨gram23, List.forall_mem_cons.mpr ⟨gram24, List.forall_mem_cons.mpr ⟨gram25, List.forall_mem_cons.mpr ⟨gram26, List.forall_mem_cons.mpr ⟨gram27, List.forall_mem_cons.mpr ⟨gram28, List.forall_mem_cons.mpr ⟨gram29, List.forall_mem_cons.mpr ⟨gram30, List.forall_mem_cons.mpr ⟨gram31, List.forall_mem_cons.mpr ⟨gram32, List.forall_mem_cons.mpr ⟨gram33, List.forall_mem_cons.mpr ⟨gram34, List.forall_mem_cons.mpr ⟨gram35, List.forall_mem_cons.mpr ⟨gram36, List.forall_mem_cons.mpr ⟨gram37, List.forall_mem_cons.mpr ⟨gram38, List.forall_mem_cons.mpr ⟨gram39, List.forall_mem_cons.mpr ⟨gram40, List.forall_mem_cons.mpr ⟨gram41, List.forall_mem_cons.mpr ⟨gram42, List.forall_mem_cons.mpr ⟨gram43, List.forall_mem_cons.mpr ⟨gram44, List.forall_mem_cons.mpr ⟨gram45, List.forall_mem_cons.mpr ⟨gram46, List.forall_mem_cons.mpr ⟨gram47, List.forall_mem_cons.mpr ⟨gram48, List.forall_mem_cons.mpr ⟨gram49, List.forall_mem_cons.mpr ⟨gram50, List.forall_mem_cons.mpr ⟨gram51, List.forall_mem_cons.mpr ⟨gram52, List.forall_mem_cons.mpr ⟨gram53, List.forall_mem_cons.mpr ⟨gram54, List.forall_mem_cons.mpr ⟨gram55, List.forall_mem_cons.mpr ⟨gram56, List.forall_mem_cons.mpr ⟨gram57, List.forall_mem_cons.mpr ⟨gram58, List.forall_mem_cons.mpr ⟨gram59, List.forall_mem_cons.mpr ⟨gram60, List.forall_mem_cons.mpr ⟨gram61, List.forall_mem_cons.mpr ⟨gram62, List.forall_mem_cons.mpr ⟨gram63, List.forall_mem_cons.mpr ⟨gram64, List.forall_mem_cons.mpr ⟨gram65, List.forall_mem_cons.mpr ⟨gram66, List.forall_mem_cons.mpr ⟨gram67, List.forall_mem_cons.mpr ⟨gram68, List.forall_mem_cons.mpr ⟨gram69, List.forall_mem_cons.mpr ⟨gram70, List.forall_mem_cons.mpr ⟨gram71, List.forall_mem_cons.mpr ⟨gram72, List.forall_mem_cons.mpr ⟨gram73, List.forall_mem_cons.mpr ⟨gram74, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem fams_g : ∀ p ∈ fams, gOK p = true := fun p hp => by
  have h := fams_ok p hp
  simp only [Bool.and_eq_true] at h; exact h.1
theorem fams_w : ∀ p ∈ fams, p.1.wf = true := fun p hp => by
  have h := fams_ok p hp
  simp only [Bool.and_eq_true] at h; exact h.2

end MooreReadGap.Cert
