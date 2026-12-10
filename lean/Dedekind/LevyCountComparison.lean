import Dedekind.LevyWordTests

/-! # The denominator-stopped PGF compared with a fixed-length dictionary -/

open Finset
namespace Dedekind.StoppedPGF
open StoppedMaximum
noncomputable section

theorem lower_comparison (h : ℝ) {Q : ℕ} (hQ : 1≤Q) (B N m : ℕ) {z : ℝ}
    (hz : z∈Gauss.unitInterval) :
    fixed h 1 B N m z-(∑ w∈slow Q B m,wordMass 0 w) ≤ side h 1 Q N z :=
  WordTest.lower_comparison h hQ B m (mark_range N hz) (fun hp => mark_antitone_prefix hp N hz)

theorem upper_comparison (h : ℝ) (Q B N m : ℕ) {z : ℝ} (hz : z∈Gauss.unitInterval) :
    side h 1 Q N z ≤ fixed h 1 B N m z + (1-MeasureTheory.volume.real (cylinders (digitWords B m)))+
      ∑ w∈fast Q B m,wordMass 0 w :=
  WordTest.upper_comparison h Q B m (mark_range N hz) (fun hp => mark_antitone_prefix hp N hz)

end
end Dedekind.StoppedPGF
