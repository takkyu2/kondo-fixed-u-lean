module

public import Kondo.LadderFlowTagged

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
variable {Y : I → Wire I M}

/-- The unmarked component has no source from the exchange at the first
scale. Its low-frequency reserve is a factor 2^20 smaller than the
budget that includes marks. We retain J when estimating its feedback. -/
theorem Cascade.plain_left (k : Cascade F W R Z H J ψ q δ s)
    (hl : 0 < l) :
    ‖J * unmarked W * F l‖ ≤ 2^3*(δ/2^20)*l := by
  have p := k.prior
  have hx : 0 < δ/2^20 := div_pos p.pos (by norm_num)
  refine k.screens.extend (s:=s) hx (k.direct_left.trans ?_) ?_ hl
  · linarith only [mul_pos hx p.scale]
  intro t ht hu
  have he : J * unmarked W * F t * F t = J * (F t * unmarked W * F t) := by
    rw [← p.commute _ ht]
    simp only [mul_assoc]
  rw [he]
  exact (Mesh.product_norm k.kernel (p.plain _ ht hu)).trans (by
    rw [one_mul]
    exact mul_le_of_le_one_right (mul_pos hx ht).le (reserve_cap p.scale hu))

theorem Cascade.next_plain (k : Cascade F W R Z H J ψ q δ s)
    (hl : 0 < l) (hs : l ≤ descend s) :
    ‖F l * unmarked (onLeft J Z) * F l‖ ≤ δ/2^20*l*reserve (descend s) l := by
  have p := k.prior
  have hδ := p.pos
  have hx : 0 < δ/2^20 := by positivity
  have ht := p.scale
  have ht' := hs.trans (descend_le ht)
  have hv := p.price.fee p.account hl
  have hn := (k.right hl hs).unmarked (by positivity) hv (price_nil _ _ _)
  rw [unmarked_right] at hn
  have h₁ := Mesh.product_norm k.kernel (Mesh.product_norm (k.screens.norm hl)
    (k.cancel _ hl hs))
  have h₂ := Mesh.product_norm (Mesh.product_norm k.kernel (p.plain _ hl ht')) k.kernel
  have h₃ := Mesh.product_norm (Mesh.product_norm (k.plain_left hl) k.high) hn
  have he : F l * unmarked (onLeft J Z) * F l =
      J * (F l * (unmarked R * F l)) + J * (F l * unmarked W * F l) * J +
      (J * unmarked W * F l) * H * (unmarked Z * F l) := by
    conv_lhs =>
      rw [unmarked_left,k.recur.zero,← mul_assoc (F l) J,← k.commute _ hl,
        mul_add,mul_add,add_mul,add_mul]
    apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·)
      · simp only [mul_assoc]
      · simp only [mul_assoc]
        rw [k.commute l hl]
    · rw [mul_assoc J (F l) (unmarked W * H * unmarked Z)]
      simp only [← mul_assoc]
      rw [mul_assoc J (F l) (unmarked W),← p.commute _ hl]
      simp only [mul_assoc]
  rw [he]
  refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add h₁ h₂))
    h₃).trans (le_trans ?_ (room_step ht hl hx)))
  have hp : 0 < δ/2^20*l*(l/s) := by positivity
  have hf : 0 ≤ δ/2^20*l*Real.sqrt (Real.sqrt s) := by positivity
  have hb := mul_le_mul_of_nonneg_right k.small hp.le
  rw [show 2^3*(δ/2^20)*l*(2^26/s)*(2^6*δ*l) =
    2^35*δ*(δ/2^20*l*(l/s)) by ring]
  linarith only [hb,hp,hf]

theorem Cascade.next_raw (k : Cascade F W R Z H J ψ q δ s) :
    Mass (onLeft J Z) (priceAt ψ q (descend s)) ((5/4)*δ*descend s) := by
  have p := k.prior
  have hδ := p.pos
  have ht := p.scale
  have hl := descend_pos ht
  have hs := descend_le ht
  have hv := p.price.fee p.account hl
  have he := k.incoming.right_one hv k.kernel
  rw [← lr] at he
  rw [k.recur,restrict_left,left_plus,left_plus]
  apply Mass.restrict hv
  exact (((k.spur.left_one hv (by positivity) k.kernel).add hv he).add hv
    k.feedback).le
      (by linarith only [mul_pos hδ hl])

theorem Cascade.next_low (k : Cascade F W R Z H J ψ q δ s)
    (hl : 0 < l) (hs : l ≤ descend s) :
    Mass (both (F l) (onLeft J Z)) (priceAt ψ q l) (δ*l*reserve (descend s) l) := by
  have p := k.prior
  have hδ := p.pos
  have ht := p.scale
  have ht' := hs.trans (descend_le ht)
  have hv := p.price.fee p.account hl
  have ha := k.screens.norm hl
  have hb := (k.collision _ hl hs).right p.price (mul_pos p.account hl) ha
  have hw := p.feed.left_one (fun _ => by have h := p.account; unfold ticket; positivity)
    (by positivity) ha
  have he := (Mass.product p.price p.account hl ht' (p.left k.screens hl ht')
    (k.right hl hs) (by positivity) hw k.high hb (by positivity)).le
      (sharp_return hδ k.small ht k.unit hl)
  have hj : both (F l) (onLeft J Z) = onLeft J (both (F l) Z) := by
    rw [both,← lr,ll,← k.commute l hl,← ll]; rfl
  have hn := le_trans (by norm_num : (0:ℝ) ≤ 1/2)
    (reserve_room (descend_pos ht) ((descend_le ht).trans k.unit) hl)
  rw [hj]
  apply Mass.left_one _ hv (by positivity) k.kernel
  rw [k.recur.both _ (k.commute l hl)]
  apply Mass.restrict hv
  exact ((((k.vanish _ hl hs).left_one hv (by positivity) ha).add hv
    ((p.low _ hl ht').right_one hv k.kernel)).add hv he).le (room_step ht hl hδ)

theorem Cascade.next (k : Cascade F W R Z H J ψ q δ s)
    (hc : ∀ l, 0 < l → unmarked (onLeft J Z) * F l = F l * unmarked (onLeft J Z)) :
    Funded F (onLeft J Z) ψ q δ (descend s) :=
  ⟨k.prior.price,k.prior.account,k.prior.pos,descend_pos k.prior.scale,k.next_raw,k.next_tag,
    fun _ hl hs => k.next_low hl hs,fun _ hl hs => k.next_plain hl hs,hc⟩

end Reduction

end Kondo
