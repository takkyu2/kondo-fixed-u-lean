module

public import Kondo.LadderFlowNumbers
public import Kondo.LadderFlowPeak
public import Kondo.LadderPin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M D : Type} {d : I → I → ℝ} {f g : I → ℝ} {w v : List M → ℝ}
  {a b c h p q r s t u : ℝ} {m : List M} {i j : I}
  {C U : I → I → ℝ} {V P Q : I → Poly I M} {dt : ℝ}
  {A B H : Matrix I I ℝ} {W Z R : I → Wire I M}
variable {ψ : M → M → ℝ} {l : ℝ}
variable [Fintype I]
variable {F : ℝ → Matrix I I ℝ} {δ : ℝ}
variable [Fintype M] {J : Matrix I I ℝ}

structure Cascade (F : ℝ → Matrix I I ℝ) (W R Z : I → Wire I M) (H J : Matrix I I ℝ)
    (ψ : M → M → ℝ) (q δ s : ℝ) : Prop where
  prior : Funded F W ψ q δ s
  small : δ ≤ 1/2^29
  unit : s ≤ 1
  screens : Screens F
  high : ‖H‖ ≤ 2^26/s
  kernel : ‖J‖ ≤ 1
  commute : ∀ l, 0 < l → J*F l = F l*J
  direct : ‖unmarked W * J‖ ≤ δ/2^20*s
  direct_left : ‖J * unmarked W‖ ≤ δ/2^20*s
  entry : Mass (both J W) (priceAt ψ q s) (δ*s)
  recur : Recur W H J R Z
  cancel : ∀ l, 0 < l → l ≤ descend s →
    ‖unmarked R * F l‖ ≤ δ/2^20*l*Real.sqrt (Real.sqrt s)/256
  spur : Mass R (priceAt ψ q (descend s)) (δ*descend s/32)
  remainder : Mass (taggedW R) (priceAt ψ q (descend s)) (δ*descend s*Real.sqrt (Real.sqrt s)/256)
  vanish : ∀ l, 0 < l → l ≤ descend s →
    Mass (onRight R (F l)) (priceAt ψ q l) (δ*l*Real.sqrt (Real.sqrt s)/64)
  collision : ∀ l, 0 < l → l ≤ descend s →
    Anchored H Z ψ (q*l) (2^12*δ*s*l)

variable {Y : I → Wire I M}

theorem Cascade.reduced (k : Cascade F W R Z H J ψ q δ s)
    (hl : 0 < l) (hs : l ≤ descend s) :
    Mass W (priceAt ψ q l) ((5/4)*δ*s) :=
  k.prior.raw.lower (price_mono k.prior.price k.prior.account hl
    (hs.trans (descend_le k.prior.scale)))

theorem Cascade.clip (k : Cascade F W R Z H J ψ q δ s)
    (hl : 0 < l) (hs : l ≤ descend s) (hb : 0 ≤ b)
    (hy : Mass Y (priceAt ψ q l) b) (ha : Anchored H Y ψ (q*l) (2^12*δ*s*l)) :
    Mass (joinedWire W H Y) (priceAt ψ q l) (b/2+δ*l/64) := by
  have p := k.prior
  have hδ := p.pos
  have ht := p.scale
  exact (Mass.product p.price p.account hl (hs.trans (descend_le ht)) (k.reduced hl hs)
    hy hb p.feed k.high ha (by positivity)).le (small_return hδ k.small ht k.unit hl hb)

/-- At the new scale, the tagged part pays for at least one power of
the scale ratio. The unmarked part sees two commuting filters. -/
theorem Cascade.outgoing (k : Cascade F W R Z H J ψ q δ s) :
    Mass (onRight W J) (priceAt ψ q (descend s)) (9/8*δ*descend s) := by
  have p := k.prior
  have ht := p.scale
  have hl := descend_pos ht
  have hv := p.price.fee p.account hl
  have hx := (p.discount hl (descend_le ht)).right_one hv k.kernel
  rw [← tagged_right] at hx
  exact (Mass.split (a:=δ/2^20*s) hv (price_nil _ _ _) (by rw [unmarked_right]; exact k.direct) hx).le
    (le_of_eq (by unfold descend; ring))

theorem Cascade.raw (k : Cascade F W R Z H J ψ q δ s) :
    Mass Z (priceAt ψ q (descend s)) (4*δ*descend s) := by
  have p := k.prior
  have hδ := p.pos
  have ht := p.scale
  have hl := descend_pos ht
  have hv := p.price.fee p.account hl
  apply Mass.absorb hv
  intro b hb hz
  have he := k.clip hl le_rfl hb hz (k.collision _ hl le_rfl)
  rw [k.recur]
  apply Mass.restrict hv
  exact ((k.spur.add hv k.outgoing).add hv he).le
    (by linarith only [mul_pos hδ hl])

theorem Cascade.right (k : Cascade F W R Z H J ψ q δ s)
    (hl : 0 < l) (hs : l ≤ descend s) :
    Mass (onRight Z (F l)) (priceAt ψ q l) (2^6*δ*l) := by
  have p := k.prior
  have hδ := p.pos
  have ht := p.scale
  have hv := p.price.fee p.account hl
  apply Mass.absorb hv
  intro b hb hz
  have he := k.clip hl hs hb hz ((k.collision _ hl hs).right p.price
    (mul_pos p.account hl) (k.screens.norm hl))
  rw [k.recur.right,k.commute l hl,← rr]
  apply Mass.restrict hv
  have hW := (p.right k.screens hl (hs.trans (descend_le ht))).right_one hv k.kernel
  have hu : Real.sqrt (Real.sqrt s) ≤ 1 := by simpa using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt k.unit)
  exact (((k.vanish _ hl hs).add hv hW).add hv he).le (by
    linarith only [mul_pos hδ hl,mul_le_mul_of_nonneg_left hu (mul_pos hδ hl).le])

end Reduction

end Kondo
