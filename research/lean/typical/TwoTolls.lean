import MoonStep

/-!
# The exact first two prices under a change of the vertex set
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}


def edgeRate (G : Finset (Point n)) : ℝ := 4*G.card/(n:ℝ)^2
def vertexRate (S : Point n) : ℝ := (S.card:ℝ)/n

theorem trace_singleton (ha : Uniform A j) (hj : 1 < j) (hr : Ranked 2 F)
    (hne : A.Nonempty) (ht : TraceTest A F 2 j d) (hg : Uniform G 1) :
    traces A F G 1 ≤ (G.card:ℝ)/n + d := by
  have hc := traces_step ha (by omega : 0 < j) hg (by decide : 0 < 2) F
  simp only [Nat.cast_zero,zero_add,one_mul] at hc
  apply hc.trans ((ht 0 (by omega) 0 (by decide) G hg).trans ?_)
  apply add_le_add_left
  have he : law A 0 (val F) = 1 := (law_empty hne _).trans (flag_yes hr.empty)
  have hu := sum_le_sum (s:=univ) (fun v _ => zero_count A F (residualAt G v) 0)
  rw [←sum_mul,residual_total hg,he,Nat.cast_one,one_mul,mul_one] at hu
  rw [pow_zero]
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (1:ℝ)/n)).trans_eq (by ring)

theorem observe_pair (hn : 0 < n) (ha : Uniform A j) (hj : 1 < j) (hr : Ranked 2 F)
    (hne : A.Nonempty) (ht : TraceTest A F 2 j d) (hg : Uniform G 2) :
    observing A F G 2 1 ≤ edgeRate G + 3*d := by
  have hl := sum_le_sum (s:=univ) (fun v _ =>
    trace_singleton ha hj hr hne ht (residual_rank hg v))
  rw [sum_add_distrib,←sum_div,residual_total hg,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at hl
  apply (ht 1 hj 1 (by decide) G hg).trans
  rw [pow_one]
  exact (add_le_add (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (2:ℝ)/n))
    le_rfl).trans_eq (by unfold edgeRate;field_simp;ring)

def excluded (S : Point n) := S.image fun v => ({v} : Point n)
def strike (S : Point n) (G : Finset (Point n)) := excluded S ∪ G

theorem row_excluded (S Y : Point n) : row (excluded S) Y = if Y = ∅ then S else ∅ := by
  ext v
  rw [mem_row]
  by_cases h : Y = ∅
  · simp [h,excluded]
  simp only [if_neg h,notMem_empty,iff_false]
  rintro ⟨hv,he⟩
  obtain ⟨w,_,hw⟩ := mem_image.mp he
  have hc := congrArg card hw
  rw [card_singleton,card_insert_of_notMem hv] at hc
  exact h (card_eq_zero.mp (by omega))

theorem vacant_next (H : Graph n 2) : nexts H ∅ = univ := by
  ext v
  have he : edges n 2 {v} = ∅ := card_eq_zero.mp (by
    rw [edges_card,card_singleton,Nat.choose_eq_zero_of_lt (by decide : 1 < 2)])
  simp [mem_nexts,fresh,he]

theorem vertex_mark (H : Graph n 2) (S X : Point n) (v : Fin n) :
    bias H (excluded S) 2 X v = flag (v ∈ S) - vertexRate S := by
  rw [bias_eq,sum_eq_single_of_mem ∅ (mem_short.mpr ⟨empty_subset _,by simp⟩)]
  · simp [mark,freq,row_excluded,vacant_next,vertexRate]
  intro Y _ hy
  simp [mark,freq,row_excluded,hy,flag]

end
end Typical.Survival
