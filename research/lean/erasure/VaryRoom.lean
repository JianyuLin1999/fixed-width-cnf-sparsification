import VaryIdeal

/-!
# Ordinary loss and the common reference parameter
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

structure Room (P p : ℝ) : Prop where
  pos : 0 < P
  small : P < 1
  lo : 3*P/4 ≤ p
  hi : p ≤ P

theorem Room.hp (ht : Room P p) : 0 < p := by linarith [ht.lo,ht.pos]
theorem Room.lt (ht : Room P p) : p < 1 := ht.hi.trans_lt ht.small

variable [DecidableEq V]

theorem ent_inside (hf : Density W p f) (hk : IdealOn W K) (hi : Inside W K f) :
    -log (mass W p K) ≤ ent W p f := by
  have ha := tilt_le hf (g:=mark K) (fun X hx hm => mark_pos.mpr (hi X hx hm))
    (fun X _ => mark_nn _ X) (mass_pos hk hf.pos hf.small)
  have he : ex W p f (fun X => log (mark K X)) = 0 := by
    rw [ex_congr (h:=fun _ => 0) (fun X hx hm => by simp [mark,hi X hx hm]) hf,hf.const]
  unfold mass
  linarith

theorem ent_ordinary (hk : IdealOn W K) (hp : 0 < p) (hp' : p < 1) :
    ent W p (ordinary W p K) = -log (mass W p K) := by
  obtain ⟨hf,hi⟩ := conditioned hk hp hp'
  unfold ent
  rw [ex_congr (h:=fun _ => -log (mass W p K)) (fun X hx hm => ?_) hf,hf.const]
  simp only [ordinary,unitize,show mark K X = 1 by simp [mark,hi X hx hm],one_div,
    log_inv,mass]

theorem ref_loss (ht : Room P p) (hf : Density W p f) (hk : IdealOn W K)
    (hi : Inside W K f) : -log (mass W (P/16) K) ≤ ent W p f / 8 := by
  have hn := ht.hp
  have h₀ : 0 < P/16/p := div_pos (by linarith [ht.pos]) hn
  have h₁ : P/16/p ≤ 1/8 := by rw [div_le_iff₀ hn]; linarith [ht.lo,ht.pos]
  have hu : P/16/p < 1 := by linarith
  have he := (ent_inside (hf.proj h₀ hu) hk (hi.proj hk hf hu)).trans (ent_proj hf h₀ h₁)
  rwa [mul_div_cancel₀ _ hn.ne'] at he

end
end Flagship.Containers.Routing.Erasure
