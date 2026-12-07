# Verified DECO Three-Party TLS Zero-Knowledge Web Oracles in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-deco/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-deco/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *DECO: Liberating Web Data Using Decentralized Oracles for TLS* by Fan Zhang, Deepak Maram, Harjasleen Malvai, Steven Goldfeder, and Ari Juels (ACM CCS 2020, pp. 1219–1238 / [arXiv:1909.00938](https://arxiv.org/abs/1909.00938)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **DECO** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **2-of-2 TLS MAC Key Secrecy (`ThreePartyMACKeyShare.lean`)**: Proves that for any fixed Prover share `k_P`, the map `k_V ↦ k_P + k_V` over `[CommRing R]` is a bijection—so before `k_V` is released, `k_mac` is information-theoretically hidden from the Prover!
- **Chronological Commit-Then-Reveal Protocol (`CommitBeforeMACKeyRelease.lean`)**: Proves that under affine Carter-Wegman / HMAC tag model `tag(k, m) = (k_P + k_V) * m + pad`, committing `m` and `tag_claimed` before `k_V` is sampled/revealed binds the Prover to at most one matching `k_V` on any unauthenticated `m' ≠ m`!
- **Context-Bound Substring Redaction (`SelectiveSubstringRedaction.lean`)**: Proves unique field-boundary parsing when committed prefix and suffix anchors bracket the private witness slice.
- **Premature `k_V` Release Forgery Counterexample (`DECOSoundnessExtractor.lean`)**: Exhibits an explicit probability-`1` fake-server forgery when Verifier reveals `k_V` before Prover commits (`Prover` computes `tag_forged := (k_P + k_V) * m_fake + pad` for arbitrary false bank balance `m_fake`!) and proves soundness under strict `t_commit < t_reveal`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Additive 2-of-2 TLS session MAC key split `k_mac = k_P + k_V` hiding `k_mac` completely from Prover alone (`k_P` view) | `prover_view_bijection_hides_mac_key`, `verifier_view_bijection_hides_mac_key`, `linear_mac_share_decomposition`, `key_rerandomization_preserves_sum`, `server_sees_standard_single_key_tag` | [`ThreePartyMACKeyShare.lean`](VerifiedDECO/ThreePartyMACKeyShare.lean) |
| Chronological transcript commitment (`t_commit < t_reveal_kV`) preventing Prover from computing `MAC_{k_P + k_V}(fakeResp)` before committing | `authentic_transcript_verifies`, `forged_message_pins_at_most_one_verifier_key`, `chronological_order_enforced`, `same_message_zero_tag_delta`, `distinct_verifier_key_rejects_fixed_forgery` | [`CommitBeforeMACKeyRelease.lean`](VerifiedDECO/CommitBeforeMACKeyRelease.lean) |
| Zero-knowledge selective JSON redaction proving public prefix/suffix context around a hidden field value | `three_segment_length_partition`, `redacted_index_disjoint_from_public_prefix_and_suffix`, `modifying_secret_slice_preserves_public_anchors`, `secret_slice_zeroed_in_public_view`, `fixed_offset_prevents_nested_field_shift` | [`SelectiveSubstringRedaction.lean`](VerifiedDECO/SelectiveSubstringRedaction.lean) |
| Complete server-response forgery if Verifier reveals `k_V` before Prover commits ciphertext (`t_reveal_kV ≤ t_commit`), plus uniform key-share hiding | `premature_kV_release_enables_arbitrary_server_forgery`, `concrete_fake_balance_forgery_when_kV_known`, `post_commit_release_catches_blind_guess`, `unanchored_substring_matches_wrong_offset` | [`DECOSoundnessExtractor.lean`](VerifiedDECO/DECOSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Total Oracle Forgery Under Symmetric TLS Keys If Verifier Releases `k_V` Before Session Commitment ([`DECOSoundnessExtractor.lean`](VerifiedDECO/DECOSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Unlike asymmetric server signatures, standard TLS 1.2/1.3 record authentication uses **symmetric** keys shared by client and server (`client` can normally forge server records to itself!); DECO overcomes this without server changes by withholding `k_V` until `P` commits to the server's encrypted response—reversing that single message order breaks soundness with probability `1`!
   - **Our Solution**: We formalize both the premature-release probability-`1` MAC forgery witness and the unique-key binding contradiction on any forged message `m' ≠ m_server` when `k_V` is revealed strictly after commitment.
2. **Context-Splice Ambiguity When JSON Key Appears Twice ([`SelectiveSubstringRedaction.lean`](VerifiedDECO/SelectiveSubstringRedaction.lean))**:
   - **Open Problem During Verification**: Proving substring `'balance:'` at an arbitrary offset could match a nested dummy object rather than the top-level account field!
   - **Our Solution**: We bind exact byte-offset intervals `[off_start, off_end)` anchored from index `0`!

## Scope

This repository mechanizes additive 3-party TLS key splitting, chronological commit-before-reveal MAC unforgeability, offset-anchored substring redaction, and premature-release forgery counterexamples of DECO.

## Axiom Audit

[`VerifiedDECO/Audit/Axioms.lean`](VerifiedDECO/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedDECO/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_deco,
  author       = {Xu, Hao},
  title        = {{Verified DECO}: A {Lean~4} Formalization of Additive Three-Party TLS MAC Key Splitting, Commit-Before-Key-Release Unforgeability, Selective Substring Redaction, and Premature-Release Forgery Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-deco}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *DECO: Liberating Web Data Using Decentralized Oracles for TLS* by Fan Zhang, Deepak Maram, Harjasleen Malvai, Steven Goldfeder, and Ari Juels (ACM CCS 2020, pp. 1219–1238 / [arXiv:1909.00938](https://arxiv.org/abs/1909.00938)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
