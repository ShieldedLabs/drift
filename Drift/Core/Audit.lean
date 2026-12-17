import Drift.Core.Spec.Protocol
import Drift.Core.Merkle
import Drift.Core.Interact
import Drift.Core.SoundSpec
import Drift.Core.OtpMask
import Drift.Core.Chained
import Drift.Core.PubTele
import Drift.Core.Sim
import Drift.Core.MerkleHiding
import Drift.Core.Signature

/-! # Drift.Core Audit Surface

Curated registry of the headline definitions and theorems of `Drift.Core`
(referenced directly by `Tests/CheckAxioms.lean` to enforce zero `sorryAx`
and zero custom axioms across the entire core engine). -/

namespace Drift.Core.Audit

-- 1. Verifier-Centric ROM Security Implications (`Spec/Protocol`)
alias adaptiveKnowledgeSound_toKnowledgeSound := Drift.Core.AdaptiveKnowledgeSound.toKnowledgeSound
alias adaptiveKnowledgeSound_toAdaptiveSound := Drift.Core.AdaptiveKnowledgeSound.toAdaptiveSound
alias knowledgeSound_toSound := Drift.Core.KnowledgeSound.toSound

-- 2. Supermartingales, Drift, and History Collision Bounds (`Drift`)
alias supermartingale_le := Drift.Core.supermartingale_le
alias supermartingale_drift_le := Drift.Core.supermartingale_drift_le
alias prob_event_le_drift := Drift.Core.prob_event_le_drift
alias weakest_link_le := Drift.Core.weakest_link_le
alias prob_le_history_event := Drift.Core.prob_le_history_event

-- 3. Merkle Trees, Deduplicated Multiproofs, and `CleanSeed` Collision Bounds (`Merkle`)
alias merkle_evalProb_not_clean_two_var_le := Drift.Core.Merkle.evalProb_not_clean_two_var_le
alias merkle_evalProb_not_cleanSeed_le := Drift.Core.Merkle.evalProb_not_cleanSeed_le
alias merkle_verifyPath_consistent := Drift.Core.Merkle.verifyPath_consistent
alias merkle_commitTree_complete := Drift.Core.Merkle.commitTree_complete
alias merkle_verifyMultiproof_consistent := Drift.Core.Merkle.verifyMultiproof_consistent

-- 4. Functional Effect-Tree Reductions & `SoundCert` Potential Calculus (`Interact`, `SoundSpec`)
alias interact_liftBase_bind := Drift.Core.Interact.liftBase_bind
alias extractNode_frozen_avoiding := Drift.Core.extractNode_frozen_avoiding
alias frozen_of_extractNode := Drift.Core.Pot.frozen_of_extractNode
alias verifyPath_backward_avoiding := Drift.Core.verifyPath_backward_avoiding
alias verifyMultiproof_backward_avoiding := Drift.Core.verifyMultiproof_backward_avoiding
alias soundCert_bind := Drift.Core.SoundCert.bind
alias soundCert_loop := Drift.Core.SoundCert.loop
alias soundCert_dloop := Drift.Core.SoundCert.dloop
alias soundCert_zeroWhen := Drift.Core.SoundCert.zeroWhen
alias soundCert_orBool := Drift.Core.SoundCert.orBool
alias soundCert_frame := Drift.Core.SoundCert.frame
alias soundCert_frameAuto := Drift.Core.SoundCert.frameAuto
alias soundCert_merklePathsOpenAuto := Drift.Core.SoundCert.merklePathsOpenAuto
alias soundCert_merkleMultiproofOpenAuto := Drift.Core.SoundCert.merkleMultiproofOpenAuto
alias pot_orBool_drift_le_prob := Drift.Core.Pot.orBool_drift_le_prob
alias soundCert_ofEmpty := Drift.Core.SoundCert.ofEmpty
alias soundCert_merklePathsOpen := Drift.Core.SoundCert.merklePathsOpen
alias soundCert_merkleMultiproofOpen := Drift.Core.SoundCert.merkleMultiproofOpen

-- 5. White-Box OTP Masking Handler & Dual Soundness Lift (`OtpMask`)
alias maskPlan_wire_comapCtx := Drift.Core.MaskPlan.wire_comapCtx
alias maskPlan_replay_comapCtx := Drift.Core.MaskPlan.replay_comapCtx
alias maskPlan_unmasked_bind := Drift.Core.MaskPlan.unmasked_bind
alias maskPlan_unmasked_loop := Drift.Core.MaskPlan.unmasked_loop
alias maskCert_toUnmaskedSoundCert := Drift.Core.MaskCert.toUnmaskedSoundCert
alias maskCert_wire_sound := Drift.Core.MaskCert.wire_sound
alias maskCert_otpMask_sound := Drift.Core.MaskCert.otpMask_sound

-- 6. Overlap-Capable Chained Sponge Compiler & Direct `CleanSeed` Soundness (`Chained`)
alias atomic_sound_at_seed := Drift.Core.Chained.atomic_sound_at_seed
alias spongeAligned_bind := Drift.Core.Chained.SpongeAligned.bind
alias spongeAligned_loop := Drift.Core.Chained.SpongeAligned.loop
alias spongeAligned_dloop := Drift.Core.Chained.SpongeAligned.dloop
alias spongeAligned_zeroWhen := Drift.Core.Chained.SpongeAligned.zeroWhen
alias spongeAligned_orBool := Drift.Core.Chained.SpongeAligned.orBool
alias spongeAligned_frame := Drift.Core.Chained.SpongeAligned.frame
alias soundCertFitsBudget_frame := Drift.Core.Chained.SoundCertFitsBudget.frame
alias soundCertFitsBudget_bind := Drift.Core.Chained.SoundCertFitsBudget.bind
alias soundCertFitsBudget_dloop := Drift.Core.Chained.SoundCertFitsBudget.dloop
alias spongeFitsBudget_bind := Drift.Core.Chained.SpongeFitsBudget.bind
alias spongeFitsBudget_dloop := Drift.Core.Chained.SpongeFitsBudget.dloop
alias spongeAligned_of_fitsBudget := Drift.Core.Chained.SpongeAligned.of_fitsBudget
alias spongePlan_auto := Drift.Core.Chained.SpongePlan.auto
alias pubTele_replay_simWire := Drift.Core.PubTele.replay_simWire
alias pubTele_toMaskPlan_comapCtx := Drift.Core.PubTele.toMaskPlan_comapCtx
alias maskSpongePlan_aligned_bind := Drift.Core.Chained.MaskSpongePlan.aligned_bind
alias maskSpongePlan_aligned_loop := Drift.Core.Chained.MaskSpongePlan.aligned_loop
alias maskSpongePlan_wire_aligned := Drift.Core.Chained.MaskSpongePlan.wire_aligned
alias spongePlan_sound_at_seed := Drift.Core.Chained.SpongePlan.sound_at_seed
alias spongePlan_knowledgeSound := Drift.Core.Chained.SpongePlan.knowledgeSound
alias spongePlan_sound := Drift.Core.Chained.SpongePlan.sound
alias spongePlan_adaptiveKnowledgeSound := Drift.Core.Chained.SpongePlan.adaptiveKnowledgeSound
alias spongePlan_adaptiveSound := Drift.Core.Chained.SpongePlan.adaptiveSound

-- 7. Programmable ROM Simulation, Sequential PoW Grinding, and ZK Composition (`Sim`)
alias hiddenLog_erasure_le := Drift.Core.hiddenLog_erasure_le
alias fs_query_to_program_le := Drift.Core.fs_query_to_program_le
alias grindReal_vs_grindSim_le := Drift.Core.grindReal_vs_grindSim_le
alias zeroKnowledgeFrom_trans := Drift.Core.zeroKnowledgeFrom_trans
alias zeroKnowledgeFrom_batch := Drift.Core.zeroKnowledgeFrom_batch

-- 8. Merkle Hiding & Key-Disjoint Multi-Tree `MerkleChain` Hiding (`MerkleHiding`)
alias hidden_queries := Drift.Core.Hides.average
alias leaf_only_hiding := Drift.Core.Merkle.hides_openings
alias merkle_commit_hiding_sim := Drift.Core.Merkle.merkle_commit_hiding_sim
alias merkle_commit_hiding := Drift.Core.Merkle.merkle_commit_hiding
alias commitTree_root_in_set_le := Drift.Core.Merkle.commitTree_root_in_set_le
alias merkle_chain_hiding_pointwise := Drift.Core.Merkle.MerkleChain.merkle_chain_hiding_pointwise
alias merkle_chain_hiding := Drift.Core.Merkle.MerkleChain.merkle_chain_hiding

-- 9. Generic ROM Digital Signatures, Seeded Compiler, & Non-Malleability (`Spec/Signature`, `Signature`)
alias palgo_evalMean_withLog := Drift.Core.PAlgo.evalMean_withLog
alias simAlgo_evalSimMean_virtualize := Drift.Core.SimAlgo.evalSimMean_virtualize
alias simAlgo_everyLeaf_virtualize_and_real_verify := Drift.Core.SimAlgo.everyLeaf_virtualize_and_real_verify
alias cma_real_vs_sim := Drift.Core.cma_real_vs_sim
alias eufCma_le_owf := Drift.Core.eufCma_le_owf
alias seededSig_signTwoPhase_eq := Drift.Core.SeededSig.signTwoPhase_eq
alias seededSig_sigDistComplete := Drift.Core.SeededSig.sigDistComplete
alias seededSig_sigComplete := Drift.Core.SeededSig.sigComplete
alias seededSig_zeroKnowledgeFrom := Drift.Core.SeededSig.zeroKnowledgeFrom
alias chained_streamVerifyAt_touchesKeys_fs := Drift.Core.Chained.streamVerifyAt_touchesKeys_fs
alias chained_verifyBool_touchesKeys_fs := Drift.Core.Chained.verifyBool_touchesKeys_fs
alias chained_seededVerify_touchesKeys_fs := Drift.Core.Chained.seededVerify_touchesKeys_fs
alias chained_spongeSig_eufCma_le_owf := Drift.Core.Chained.spongeSig_eufCma_le_owf

end Drift.Core.Audit
