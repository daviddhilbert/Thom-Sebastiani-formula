import AllExponentSection4.Basic
import AllExponentSection4.Polyhedral
import AllExponentSection4.Prepared
import AllExponentSection4.Scalar
import AllExponentSection4.ValueFubini
import AllExponentSection4.Presentation
import AllExponentSection4.AngularBases
import AllExponentSection4.AngularGerms
import AllExponentSection4.AngularGround
import AllExponentSection4.AngularRepresentatives
import AllExponentSection4.AngularSpreading
import AllExponentSection4.AngularGermInvariant
import AllExponentSection4.Independence
import AllExponentSection4.Convolution

/-! # Section 4 of the paper: Motivic volumes of prepared sets

* `Basic`: rational polyhedral sets, `χ_b` over small bases and of fibers, constructible functions,
  scalar Milnor slices, sets and maps over `𝕊₀` regarded over `𝕊`.
* `Polyhedral`: Lemma 4.1 (polyhedral Fubini).
* `Prepared`: prepared pieces, Lemma 4.2 (evaluation on prepared pieces), Corollary 4.3.
* `Scalar`: Lemma 4.4 (scalar invariance).
* `ValueFubini`: Lemma 4.5 (integration over a value coordinate).
* `Presentation`: leading-term maps, presentations (4.1), the class `∫^ac[A, ρ]`.
* `Independence`: Lemma 4.6 (independence of the presentation); its proof uses `AngularBases`,
  `AngularGerms`, `AngularGround`, `AngularRepresentatives`, `AngularSpreading`,
  `AngularGermInvariant`.
* `Convolution`: Lemma 4.7 (convolutions as volumes).

See `TARGETS.md` in this folder. -/
