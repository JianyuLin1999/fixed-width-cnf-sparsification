import ClockProjection

/-!
# Admissible laws at componentwise reference rates
-/
namespace Flagship.Containers.Routing.Vertex
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {P p a b c d α β γ : V → ℝ}
variable {q t s x y z w u₀ ρ ℓ δ η : ℝ} {j k r m n : ℕ}
open Erasure (IdealOn Inside)

section
variable [DecidableEq V]

def mass (W : Finset V) (p : V → ℝ) (K : Graph V) := avg W p (Erasure.mark K)

theorem mass_pos (hk : IdealOn W K) (hp : 0 ≺ p) (hp' : p ≺ 1) :
    0 < mass W p K :=
  avg_positive_at hp hp' (fun X _ => Erasure.mark_nn K X) (empty_subset _) (Erasure.mark_pos.mpr hk.empty)

theorem mass_le (hp : 0 ≺ p) (hp' : p ≺ 1) (ha : G ⊆ K) :
    mass W p G ≤ mass W p K := by
  apply avg_le hp.le hp'.le
  intro X _
  by_cases he : X ∈ G
  · simp [Erasure.mark,he,ha he]
  simpa only [Erasure.mark,he,if_false] using Erasure.mark_nn K X

def ordinary (W : Finset V) (p : V → ℝ) (K : Graph V) := unitize W p (Erasure.mark K)

theorem conditioned (hk : IdealOn W K) (hp : 0 ≺ p) (hp' : p ≺ 1) :
    Density W p (ordinary W p K) ∧ Inside W K (ordinary W p K) := by
  have hm := mass_pos hk hp hp'
  exact ⟨normal hp hp' (fun X _ => Erasure.mark_nn K X) hm,
    fun _ _ h => Erasure.mark_pos.mp ((normal_pos hm).mp h)⟩

theorem inside_proj (hk : IdealOn W K) (hf : Density W p f) (hi : Inside W K f)
    (hb : β ≺ 1) : Inside W K (Vertex.proj W p β f) := by
  intro Y hy h
  obtain ⟨X,hx,hyx,hX⟩ := proj_below hf hb hy h
  exact hk.lower hyx (hi X hx hX)

end

structure Room (P p : V → ℝ) : Prop where
  pos : 0 ≺ P
  small : P ≺ 1
  lo : ∀ i, 3*P i/4 ≤ p i
  hi : p ≤ P

theorem Room.hp (ht : Room P p) : 0 ≺ p := by
  intro i
  change 0 < p i
  linarith [ht.lo i,show 0 < P i from ht.pos i]

theorem Room.lt (ht : Room P p) : p ≺ 1 := fun i => (ht.hi i).trans_lt (ht.small i)

theorem Room.ref_pos (ht : Room P p) : 0 ≺ P/16 :=
  fun i => div_pos (show 0 < P i from ht.pos i) (by norm_num : (0:ℝ) < 16)

theorem Room.ref_lt (ht : Room P p) : P/16 ≺ 1 := by
  intro i
  change P i / 16 < 1
  linarith [show P i < 1 from ht.small i]

variable [DecidableEq V]

theorem ent_inside (hf : Density W p f) (hk : IdealOn W K) (hi : Inside W K f) :
    -log (mass W p K) ≤ ent W p f := by
  have ha := tilt_le hf (g:=Erasure.mark K) (fun X hx hm => Erasure.mark_pos.mpr (hi X hx hm))
    (fun X _ => Erasure.mark_nn _ X) (mass_pos hk hf.pos hf.small)
  have he : ex W p f (fun X => log (Erasure.mark K X)) = 0 := by
    rw [ex_congr (h:=fun _ => 0) (fun X hx hm => by simp [Erasure.mark,hi X hx hm]) hf,hf.const]
  unfold mass
  linarith

theorem ent_ordinary (hk : IdealOn W K) (hp : 0 ≺ p) (hp' : p ≺ 1) :
    ent W p (ordinary W p K) = -log (mass W p K) := by
  obtain ⟨hf,hi⟩ := conditioned hk hp hp'
  unfold ent
  rw [ex_congr (h:=fun _ => -log (mass W p K)) (fun X hx hm => ?_) hf,hf.const]
  simp only [ordinary,unitize,show Erasure.mark K X = 1 by simp [Erasure.mark,hi X hx hm],one_div,
    log_inv,mass]

theorem ref_loss (ht : Room P p) (hf : Density W p f) (hk : IdealOn W K)
    (hi : Inside W K f) : -log (mass W (P/16) K) ≤ ent W p f / 8 := by
  have h₀ : 0 ≺ P/16/p := fun i =>
    div_pos (show 0 < P i/16 from ht.ref_pos i) (show 0 < p i from ht.hp i)
  have h₁ : P/16/p ≤ eighth := by
    intro i
    change P i/16/p i ≤ 1/8
    rw [div_le_iff₀ (show 0 < p i from ht.hp i)]
    linarith [ht.lo i,show 0 < P i from ht.pos i]
  have hu := tiny_lt h₁
  have he := (ent_inside (hf.proj h₀ hu) hk (inside_proj hk hf hi hu)).trans (ent_proj hf h₀ h₁)
  have hr : p*(P/16/p) = P/16 := funext fun i =>
    mul_div_cancel₀ (P i/16) (show 0 < p i from ht.hp i).ne'
  rwa [hr] at he

def action (W : Finset V) (P p : V → ℝ) (K : Graph V) (f : Finset V → ℝ) :=
  ent W p f - 2*ent W (p*eighth) (proj W p eighth f) + 2*log (mass W (P/16) K)

structure Trial (W : Finset V) (P p : V → ℝ) (K : Graph V) (f : Finset V → ℝ) : Prop where
  times : Room P p
  ideal : IdealOn W K
  prob : Density W p f
  inside : Inside W K f

structure Chosen (W : Finset V) (P p : V → ℝ) (K : Graph V) (f : Finset V → ℝ)
    : Prop extends Trial W P p K f where
  least : ∀ ⦃G : Graph V⦄ ⦃g : Finset V → ℝ⦄, G ⊆ K → Trial W P p G g →
    action W P p K f ≤ action W P p G g

theorem Trial.lower (ht : Trial W P p K f) : ent W p f / 2 ≤ action W P p K f := by
  unfold action
  linarith [ent_proj (β:=eighth) ht.prob e_pos (le_refl _),
    ref_loss ht.times ht.prob ht.ideal ht.inside]

theorem Trial.nn (ht : Trial W P p K f) : 0 ≤ action W P p K f :=
  le_trans (div_nonneg (ent_nn ht.prob) (by norm_num)) ht.lower

theorem initial_trial (ht : Room P p) (hk : IdealOn W K) :
    Trial W P p K (ordinary W p K) ∧
    action W P p K (ordinary W p K) ≤ -log (mass W p K) := by
  obtain ⟨hf,hi⟩ := conditioned hk ht.hp ht.lt
  refine ⟨⟨ht,hk,hf,hi⟩,?_⟩
  have hn := ht.ref_pos
  have hu := ht.ref_lt
  have hm : mass W (P/16) K ≤ 1 := by
    apply avg_mono hn.le hu.le
    intro X _
    unfold Erasure.mark; split <;> norm_num
  unfold action
  rw [ent_ordinary hk ht.hp ht.lt]
  linarith [ent_nn (hf.proj e_pos e_lt),log_nonpos (mass_pos hk hn hu).le hm]

end
end Flagship.Containers.Routing.Vertex
