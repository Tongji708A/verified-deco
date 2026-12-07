import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Additive three-party TLS MAC key sharing

DECO (Zhang et al., CCS 2020) splits the TLS MAC key additively between the prover
and the verifier: `k_mac = k_P + k_V`. Each party sees only its own share. The
server still checks a standard single-key tag, and the two parties can compute a
linear MAC tag from their shares without reconstructing `k_mac`.
-/

namespace VerifiedDECO.ThreePartyMACKeyShare

variable {R : Type*} [CommRing R]

/-- Fix the prover share. Every target MAC key has a unique verifier share. -/
theorem prover_view_bijection_hides_mac_key (k_P k_target : R) :
    ∃! k_V : R, k_P + k_V = k_target := by
  refine ⟨k_target - k_P, ?_, ?_⟩
  · ring
  · intro k_V hk
    linear_combination hk

/-- Fix the verifier share. Every target MAC key has a prover share. -/
theorem verifier_view_bijection_hides_mac_key (k_V k_target : R) :
    ∃ k_P : R, k_P + k_V = k_target := by
  refine ⟨k_target - k_V, ?_⟩
  ring

/-- Two-party linear MAC evaluation without reconstructing `k_mac`. -/
theorem linear_mac_share_decomposition (k_P k_V msg pad_P pad_V : R) :
    (k_P + k_V) * msg + pad_P + pad_V =
      (k_P * msg + pad_P) + (k_V * msg + pad_V) := by
  ring

/-- Adding a mask to one share and subtracting it from the other preserves the key. -/
theorem key_rerandomization_preserves_sum (k_P k_V mask : R) :
    (k_P + mask) + (k_V - mask) = k_P + k_V := by
  ring

/-- The server observes the ordinary single-key tag of the reconstructed MAC key. -/
theorem server_sees_standard_single_key_tag (k_P k_V k_mac msg pad : R)
    (h : k_mac = k_P + k_V) :
    (k_P + k_V) * msg + pad = k_mac * msg + pad := by
  subst_vars
  rfl

end VerifiedDECO.ThreePartyMACKeyShare
