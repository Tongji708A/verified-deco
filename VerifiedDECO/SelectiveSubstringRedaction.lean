import Mathlib.Data.Int.Basic

/-!
# Offset-anchored selective substring redaction

DECO (Zhang et al., CCS 2020) reveals a TLS document while hiding a
contiguous secret witness. A document `doc : ℕ → ℕ` of length `L` is split
at fixed offsets `s ≤ e ≤ L` into a public prefix `[0, s)`, a redacted
secret slice `[s, e)`, and a public suffix `[e, L)`. The public view
replaces every index in the secret slice by `0` and leaves every other
index unchanged, so a nested field cannot slide onto a different offset.
-/

namespace VerifiedDECO.SelectiveSubstringRedaction

/-- Public view of `doc`: indices in `[s, e)` are replaced by `0`. -/
def redactDoc (doc : ℕ → ℕ) (s e : ℕ) (i : ℕ) : ℕ :=
  if s ≤ i ∧ i < e then 0 else doc i

/-- Prefix, secret slice, and suffix lengths add up to the document length. -/
theorem three_segment_length_partition (s e L : ℕ) (hs : s ≤ e) (he : e ≤ L) :
    s + (e - s) + (L - e) = L := by
  omega

/-- An index inside the secret slice is outside both public segments. -/
theorem redacted_index_disjoint_from_public_prefix_and_suffix (s e i : ℕ)
    (h : s ≤ i ∧ i < e) : ¬(i < s) ∧ ¬(e ≤ i) := by
  omega

/-- Zeroing `[s, e)` leaves the public prefix and the public suffix unchanged. -/
theorem modifying_secret_slice_preserves_public_anchors (doc : ℕ → ℕ) (s e i : ℕ) :
    (i < s → redactDoc doc s e i = doc i) ∧ (e ≤ i → redactDoc doc s e i = doc i) := by
  constructor
  · intro
    unfold redactDoc
    split
    · omega
    · rfl
  · intro
    unfold redactDoc
    split
    · omega
    · rfl

/-- Every index of the secret slice reads as zero in the public view. -/
theorem secret_slice_zeroed_in_public_view (doc : ℕ → ℕ) (s e i : ℕ)
    (h : s ≤ i ∧ i < e) : redactDoc doc s e i = 0 := by
  unfold redactDoc
  simp [h]

/-- Distinct fixed offsets stay distinct even when the nested field value matches. -/
theorem fixed_offset_prevents_nested_field_shift (offset1 offset2 val : ℕ)
    (h : offset1 ≠ offset2) : (offset1, val) ≠ (offset2, val) := by
  simp [Prod.mk.injEq, h]

end VerifiedDECO.SelectiveSubstringRedaction
