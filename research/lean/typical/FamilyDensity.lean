import Ratio
import Incidences

/-!
# Large increments in a family selected after seeing the host

The denominator is the ideal volume, common to all prefixes of the
same length. No approximation error is paid in normalizing a child.
-/
namespace Typical.Extensions
open Finset Induced Trials Incidences
open scoped Classical
noncomputable section
variable {n k p Q t : ℕ} {H : Graph n k} {X : Point n} {h a σ : ℝ}

structure Control (H : Graph n k) (p Q : ℕ) (h a σ : ℝ) : Prop where
  size : 0 < n
  rank : 2 ≤ k
  width : k ≤ p
  rows : Rows H Q h
  nonneg : 0 ≤ h
  small : 3^p*h ≤ 1
  alpha : 0 < a
  precision : 16*(3^p*h) ≤ a^2
  ordinary : h ≤ σ
  budget : 8 ≤ σ*a^2*loss n k Q

theorem Control.hk (c : Control H p Q h a σ) : 0 < k := by have := c.rank; omega

theorem Control.one (c : Control H p Q h a σ) : h ≤ 1 :=
  (le_mul_of_one_le_left c.nonneg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=p))).trans c.small

theorem Control.pos (c : Control H p Q h a σ) : 0 ≤ σ := c.nonneg.trans c.ordinary

def freq (H : Graph n k) (F : Finset (Point n)) (p : ℕ) (X : Point n) : ℝ :=
  ((F ∩ grows H X p).card:ℝ) / ideal n k X.card p

theorem freq_nonneg (H : Graph n k) (F : Finset (Point n)) (p : ℕ) (X : Point n) :
    0 ≤ freq H F p X := by unfold freq ideal volume; positivity

def exceptional (H : Graph n k) (F : Finset (Point n)) (p : ℕ) (a : ℝ) (X : Point n) :=
  (nexts H X).filter fun v => freq H F p X + a < freq H F p (insert v X)

theorem Control.system (c : Control H p Q h a σ) (hq : X.card+1+p ≤ Q)
    {C : Finset (Fin n)} (hc : C ⊆ nexts H X) :
    System (grows H X p) C (fun v => grows H (insert v X) p)
      (ratio n k X.card p) (ideal n k X.card p) (3^p*h) :=
  ⟨fun v _ => grows_anti (subset_insert v _),
    (c.rows.growth c.hk c.size c.nonneg c.one (X:=X) (p:=p) (by omega)).2,
    fun _ hv => c.rows.child c.hk c.size c.nonneg c.one hq (hc hv),
    fun _ hv _ hw hne => (c.rows.neighbors c.hk c.size c.nonneg c.one hq (hc hv) (hc hw) hne).2⟩

theorem Control.exceptions (c : Control H p Q h a σ) (hq : X.card+1+p ≤ Q)
    (F : Finset (Point n)) :
    a^2*((exceptional H F p a X).card * ratio n k X.card p) ≤ 8 := by
  have hc : exceptional H F p a X ⊆ nexts H X := filter_subset _ _
  have he := c.nonneg
  refine (c.system hq hc).large_deviation (by positivity) c.small
    (ratio_pos c.size _ _ _).le (ideal_pos c.size _ _ _) c.alpha c.precision
    (F:=F ∩ grows H X p) inter_subset_right ?_
  intro v hv
  have hf := (mem_filter.mp hv).2
  have hx := (mem_nexts.mp (hc hv)).1
  have hs : grows H (insert v X) p ⊆ grows H X p := grows_anti (subset_insert v _)
  rw [inter_assoc,inter_eq_right.mpr hs]
  have hi := ideal_pos c.size k X.card p
  have hr := ratio_pos c.size k X.card p
  change freq H F p X + a < freq H F p (insert v X) at hf
  rw [freq,freq,card_insert_of_notMem hx,ideal_next c.hk c.size X.card,
    lt_div_iff₀ (by positivity),add_mul] at hf
  rw [show ((F ∩ grows H X p).card:ℝ) / ideal n k X.card p *
    (ratio n k X.card p * ideal n k X.card p) =
    ratio n k X.card p * (F ∩ grows H X p).card by field_simp] at hf
  linarith

theorem freq_child (hk : 0 < k) (hn : 0 < n) (F : Finset (Point n))
    {v : Fin n} (hv : v ∈ nexts H X) :
    ratio n k X.card p * freq H F p (insert v X) ≤ freq H F p X := by
  have hs : grows H (insert v X) p ⊆ grows H X p := grows_anti (subset_insert v _)
  have hr := ratio_pos hn k X.card p
  rw [freq,freq,card_insert_of_notMem (mem_nexts.mp hv).1,ideal_next hk hn X.card,
    ← div_div,← mul_div_assoc,mul_div_cancel₀ _ hr.ne']
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (inter_subset_inter
    Subset.rfl hs))) (ideal_pos hn _ _ _).le

end
end Typical.Extensions
