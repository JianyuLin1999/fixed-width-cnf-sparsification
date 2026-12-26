import ClockTrial

/-!
# Separating the entropy contribution of forced singleton edges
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

theorem singleton_loss (hp : 0 < x) (hu : x < 1) (h : 0 ≤ y) (hy : y ≤ x/4) :
    3*x/4 - 2*y ≤ -(3/4)*log (1-x) + 2*log (1-y) := by
  have hb := div_nonneg h hp.le
  have hh : y/x ≤ 1/4 := by rw [div_le_iff₀ hp]; linarith
  have hs := Erasure.log_mix hb (by linarith) one_pos (sub_pos.mpr hu)
  rw [log_one,show (1-y/x)*1+y/x*(1-x) = 1-y by field_simp; ring] at hs
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (sub_pos.mpr hu))
    (show 0 ≤ 3/4-2*(y/x) by linarith)
  have hz : (y/x)*x = y := div_mul_cancel₀ _ hp.ne'
  linarith

variable [DecidableEq V]

theorem mass_remove (hk : IdealOn W K) (hi : i ∈ W)
    (hn : {i} ∉ K) (p : V → ℝ) :
    mass W p K = (1-p i)*mass (W.erase i) p K := by
  have he : (fun X => Erasure.mark K (insert i X)) = fun _ => 0 := by
    funext X
    exact if_neg (fun h : insert i X ∈ K =>
      hn (hk.lower (singleton_subset_iff.mpr (mem_insert_self _ _)) h))
  unfold mass
  conv_lhs => rw [←insert_erase hi,avg_insert (notMem_erase i W),he,avg_const,mul_zero,add_zero]

theorem pure_loss (ht : Room P p) (hk : IdealOn W K) :
    0 ≤ -(3/4)*log (mass W p K)+2*log (mass W (P/16) K) := by
  obtain ⟨hf,hi⟩ := conditioned hk ht.hp ht.lt
  have he := ref_loss ht hf hk hi
  have hu := ent_nn hf
  rw [ent_ordinary hk ht.hp ht.lt] at he hu
  linarith

theorem forced_loss (ht : Room P p) (hk : IdealOn W K) (hs : S ⊆ W)
    (hn : ∀ i ∈ S, {i} ∉ K) :
    (∑ i ∈ S, (3*p i/4-P i/8)) ≤
      -(3/4)*log (mass W p K)+2*log (mass W (P/16) K) := by
  induction S using Finset.induction_on generalizing W with
  | empty => simpa using pure_loss ht hk
  | @insert i S hi ih =>
    obtain ⟨hw,hs⟩ := insert_subset_iff.mp hs
    have hno := hn i (mem_insert_self _ _)
    have he : IdealOn (W.erase i) K := by
      refine ⟨hk.empty,?_,hk.lower⟩
      intro X hx v hv
      refine mem_erase.mpr ⟨?_,hk.ground hx hv⟩
      exact fun he => hno (hk.lower (singleton_subset_iff.mpr (he ▸ hv)) hx)
    have hS : S ⊆ W.erase i :=
      fun v hv => mem_erase.mpr ⟨fun h => hi (h ▸ hv),hs hv⟩
    have hh := ih he hS (fun v hv => hn v (mem_insert_of_mem hv))
    have hp : p i < 1 := ht.lt i
    have hu : P i / 16 < 1 := ht.ref_lt i
    have hg := singleton_loss (ht.hp i) hp (show 0 ≤ P i/16 from ht.ref_pos.le i)
      (by linarith [ht.lo i,show 0 < P i from ht.pos i])
    rw [sum_insert hi,mass_remove hk hw hno,mass_remove hk hw hno (P/16),
      log_mul (sub_pos.mpr hp).ne' (mass_pos he ht.hp ht.lt).ne',
      show (P/16) i = P i/16 from rfl,
      log_mul (sub_pos.mpr hu).ne' (mass_pos he ht.ref_pos ht.ref_lt).ne']
    linarith only [hh,hg]

theorem Trial.forced (ht : Trial W P p K f) :
    (∑ i ∈ Erasure.boundary W K ∅, (3*p i/4-P i/8)) ≤ action W P p K f := by
  have hl := forced_loss ht.times ht.ideal (S:=Erasure.boundary W K ∅)
    (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)
  have hh := ent_inside ht.prob ht.ideal ht.inside
  unfold action
  linarith only [hl,hh,ent_proj (β:=eighth) ht.prob e_pos le_rfl]

end
end Flagship.Containers.Routing.Vertex
