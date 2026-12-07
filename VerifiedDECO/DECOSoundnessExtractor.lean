import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring

/-!
# DECO soundness extractor

DECO (Zhang et al., CCS 2020) authenticates a server message with the affine
universal MAC `t = (k_P + k_V) * m + b`. The verifier must reveal `k_V` only
after the prover commits to the claimed message and tag. An unanchored byte
match is not a proof of position.
-/

namespace VerifiedDECO.DECOSoundnessExtractor

/-- Revealing `k_V` before the prover commits lets the prover retag any false
balance. The forged tag equals the honest MAC on `m_fake`, so the verifier
check accepts. -/
theorem premature_kV_release_enables_arbitrary_server_forgery
    {R : Type*} [CommRing R] (k_P k_V m_srv m_fake b : R) :
    let t_srv := (k_P + k_V) * m_srv + b
    let t_forged := t_srv + (k_P + k_V) * (m_fake - m_srv)
    t_forged = (k_P + k_V) * m_fake + b := by
  ring

/-- Concrete million-unit balance forgery once both key shares are known. -/
theorem concrete_fake_balance_forgery_when_kV_known :
    ((7 + 11) * 10 + 5) + (7 + 11) * (1000000 - 10)
      = (7 + 11) * 1000000 + 5 := by
  decide

/-- A blind guess of `k_V`, committed as `delta_guess = (7 + 3) * 10 = 100`
before the true share `k_V = 11` is revealed, fails the tag-delta check for
`m_fake = 20` against `m_srv = 10`. -/
theorem post_commit_release_catches_blind_guess :
    (7 + 3) * 10 = 100 ∧ 100 ≠ (7 + 11) * (20 - 10) := by
  decide

/-- The same payload byte occurs at two offsets, so a substring match without
an anchor at byte `0` does not identify a unique position. -/
theorem unanchored_substring_matches_wrong_offset :
    let doc : ℕ → ℕ := fun i => if i = 1 ∨ i = 5 then 42 else 0
    doc 1 = 42 ∧ doc 5 = 42 ∧ 1 ≠ 5 := by
  decide

end VerifiedDECO.DECOSoundnessExtractor
