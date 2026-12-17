import WindowLower

/-!
# Common neighborhoods below the earlier of two ranks

For v ≤ w the prefix strictly below v is disjoint from both anchors.
The case v = w gives the single-anchor estimate.
-/
namespace Typical.Ranks
open Finset Extensions Signal Induced Blocks Packing Filter Links Face Trials
open scoped Classical Topology
noncomputable section
variable {n : ℕ} {H : Graph n 2} {v w : Fin n} {h : ℝ}

def zone (H : Graph n 2) (v w : Fin n) :=
  Iio v ∩ nexts H {v,w}

def avg (v w : Fin n) := (v.val:ℝ) / 2^(({v,w} : Point n).card)

theorem avg_pos (v w : Fin n) : 0 ≤ avg v w := by unfold avg; positivity

theorem avg_lower (hv : n ≤ 4*v.val) (w : Fin n) :
    (n:ℝ)/16 ≤ avg v w := by
  have h : (({v,w} : Point n).card) ≤ 2 := (card_insert_le _ _).trans (by simp)
  have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  have hh : (n:ℝ) ≤ 4*v.val := by exact_mod_cast hv
  rw [avg,le_div_iff₀ (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)]

theorem single_avg (v : Fin n) : avg v v = (v.val:ℝ)/2 := by simp [avg]

theorem pair_avg (h : v < w) : avg v w = (v.val:ℝ)/4 := by
  rw [avg,card_eq_two.mpr ⟨v,w,h.ne,rfl⟩]
  norm_num

theorem below (hv : v ≤ w) (u : Fin n) (hu : u ∈ Iio v) : u ∉ ({v,w} : Point n) := by
  have hl := mem_Iio.mp hu
  simp [hl.ne,(hl.trans_le hv).ne]

theorem test (hv : v ≤ w) (hh : 0 < h) (hh' : h ≤ 1) :
    prob (fails (fun H => Around h (avg v w) (zone H v w).card)) ≤
      2 * Real.exp (-(h^2*avg v w)/16) := by
  let X : Point n := {v,w}
  let g := fun u : Fin n => fresh 2 X {u}
  have hd (u) (hu : u ∈ Iio v) : (g u).card = X.card := by
    rw [show g u = fresh 2 X {u} from rfl,card_one (by decide : 0 < 2) (below hv u hu)]
    simp [X]
  have hp : (↑(Iio v) : Set (Fin n)).PairwiseDisjoint g := by
    intro u hu t ht hn
    apply disjoint_left.mpr
    intro e he hf
    have ha := (mem_one (below hv u hu)).mp he
    have hb := (mem_one (below hv t ht)).mp hf
    exact below hv u hu ((mem_insert.mp (hb.2 ha.1)).resolve_left hn)
  have he (H : Graph n 2) : Trials.successes (Iio v) g H = zone H v w := by
    ext u
    simp only [Trials.successes,mem_filter,zone,mem_inter,mem_nexts]
    exact ⟨fun p => ⟨p.1,below hv u p.1,p.2⟩,fun p => ⟨p.1,p.2.2⟩⟩
  have ha : ((Iio v).card:ℝ)/2^X.card = avg v w := by rw [Fin.card_Iio]; rfl
  have hl := mul_le_of_le_one_left (avg_pos v w) (show 1-h/2 ≤ 1 by linarith)
  have ht := concentration hd hp hh hh' (avg_pos v w) (hl.trans ha.ge) ha.le
  simp_rw [he] at ht
  exact ht

def Group (n : ℕ) := (univ : Finset (Fin n × Fin n)).filter fun p =>
  p.1 ≤ p.2 ∧ n ≤ 4*p.1.val

def Fit (h : ℝ) (n : ℕ) (H : Graph n 2) :=
  ∀ p ∈ Group n, Around h (avg p.1 p.2) (zone H p.1 p.2).card

theorem bounds (hh : 0 < h) (hh' : h ≤ 1) (n : ℕ) :
    prob (fails (Fit h n)) ≤ (n:ℝ)^2 * (2 * Real.exp (-(h^2*n)/256)) := by
  have hs : ((Group n).card:ℝ) ≤ (n:ℝ)^2 := by
    have hc := card_le_univ (Group n)
    rw [Fintype.card_prod,Fintype.card_fin,← sq] at hc
    exact_mod_cast hc
  apply le_trans _ (mul_le_mul_of_nonneg_right hs (by positivity :
    0 ≤ 2 * Real.exp (-(h^2*n)/256)))
  apply all_tests (Group n)
  rintro ⟨v,w⟩ hp
  obtain ⟨hv,hv'⟩ := (mem_filter.mp hp).2
  apply (test hv hh hh').trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (avg_lower hv' w) (sq_nonneg h)]

end
end Typical.Ranks
