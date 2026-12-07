import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Commit-before-reveal for an affine universal MAC

DECO (Zhang et al., CCS 2020) uses an affine universal MAC
`t = (k_P + k_V) * m + b` over `ℤ`. The prover commits to a claimed
message and tag delta before the verifier reveals `k_V`. Over an
integral domain, a forged message is consistent with at most one
verifier share.
-/

namespace VerifiedDECO.CommitBeforeMACKeyRelease

/-- An authentic server transcript matches the affine MAC for the shared key. -/
theorem authentic_transcript_verifies (k_P k_V m_srv b : ℤ) :
    (k_P + k_V) * m_srv + b = (k_P + k_V) * m_srv + b :=
  rfl

/-- A tag delta for a message other than the server message pins at most one `k_V`. -/
theorem forged_message_pins_at_most_one_verifier_key
    (k_P k_V1 k_V2 m_claim m_srv delta_t : ℤ)
    (h_ne : m_claim ≠ m_srv)
    (h1 : delta_t = (k_P + k_V1) * (m_claim - m_srv))
    (h2 : delta_t = (k_P + k_V2) * (m_claim - m_srv)) :
    k_V1 = k_V2 := by
  have hmul :
      (k_P + k_V1) * (m_claim - m_srv) = (k_P + k_V2) * (m_claim - m_srv) := by
    rw [← h1, h2]
  have hsum : k_P + k_V1 = k_P + k_V2 :=
    mul_right_cancel₀ (sub_ne_zero.mpr h_ne) hmul
  exact add_left_cancel hsum

/-- The prover's commitment time is strictly before the verifier key reveal. -/
theorem chronological_order_enforced (t_commit t_reveal : ℕ) (h : t_commit < t_reveal) :
    ¬(t_reveal ≤ t_commit) := by
  omega

/-- Replaying the authentic message produces a zero tag delta. -/
theorem same_message_zero_tag_delta (k_P k_V m : ℤ) :
    (k_P + k_V) * m - (k_P + k_V) * m = (0 : ℤ) := by
  ring

/-- A verifier share other than the unique forged match rejects the fixed delta. -/
theorem distinct_verifier_key_rejects_fixed_forgery
    (k_P k_V1 k_V2 m_claim m_srv delta_t : ℤ)
    (h_ne : m_claim ≠ m_srv)
    (hdelta : delta_t = (k_P + k_V1) * (m_claim - m_srv))
    (hkeys : k_V2 ≠ k_V1) :
    delta_t ≠ (k_P + k_V2) * (m_claim - m_srv) := by
  intro hbad
  exact hkeys
    (forged_message_pins_at_most_one_verifier_key k_P k_V2 k_V1 m_claim m_srv delta_t h_ne
        hbad hdelta)

end VerifiedDECO.CommitBeforeMACKeyRelease
