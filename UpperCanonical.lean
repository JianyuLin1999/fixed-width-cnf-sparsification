import UpperSubclauseRate
import SparsificationLemma.Cal.Alpha

/-! The upstream rational-input algorithm with its original nested ceilings,
including width two. The coefficient of each fixed-width estimate may depend
on k, and is uniform over the sizes of nonempty subclauses. -/
namespace ExactWidth.Upper
open Groundwork.Sparsify SparsificationLemma SparsificationLemma.Cal

private theorem ceiling_bracket (k : ℕ) (q : ℚ) (hq : 0<q) :
    (xC k q:ℝ)/16*(logC k q:ℝ) ≤ (alphaC k q:ℝ) ∧
    (alphaC k q:ℝ) ≤ (xC k q:ℝ)/16*(logC k q:ℝ)+1 := by
  let v := 2*((k:ℚ)-1)^2/q*(logC k q:ℚ)
  have hh : v = xC k q/16*(logC k q:ℚ) := by dsimp [v,xC]; ring
  have vp : 0≤v := by dsimp [v]; positivity
  have low : xC k q/16*(logC k q:ℚ) ≤ (alphaC k q:ℚ) := by
    rw [←hh]; exact Nat.le_ceil _
  have high : (alphaC k q:ℚ) ≤ xC k q/16*(logC k q:ℚ)+1 := by
    rw [←hh]; exact (Nat.ceil_lt_add_one vp).le
  exact ⟨by exact_mod_cast low,by exact_mod_cast high⟩

/-- Sharp estimate on the actual integer alphaC, without substituting
a different integer for the algorithm's parameter. -/
theorem canonical_parameter (k : ℕ) (hk : 2≤k) :
    ∃ B δ : ℝ, 0<B ∧ 0<δ ∧ ∀ q:ℚ, 0<q → (q:ℝ)≤δ →
      1≤alphaC k q ∧ yC k (alphaC k q) ≤ (q:ℝ) ∧
      32*(alphaC k q:ℝ) ≤ B*(Real.log (1/(q:ℝ))/(q:ℝ)) := by
  let A := 32*((k:ℝ)-1)^2
  let T := 128+A
  have kr : (2:ℝ)≤k := by exact_mod_cast hk
  have a1 : 1≤A := by dsimp [A]; nlinarith [sq_nonneg ((k:ℝ)-2)]
  have ap : 0<A := by linarith
  have tp : 0<T := by dsimp [T]; positivity
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(6*A+32)/Real.log 2,1/T,by positivity,by positivity,?_⟩
  intro q qp qd
  have ep : (0:ℝ)<q := by exact_mod_cast qp
  let z : ℝ := 1/(q:ℝ)
  have zp : 0<z := by dsimp [z]; positivity
  have tz : T≤z := by
    apply (le_div_iff₀ ep).2
    simpa [mul_comm] using (le_div_iff₀ tp).1 qd
  have az : A≤z := by dsimp [T] at tz; linarith
  have zz : 128≤z := by dsimp [T] at tz; linarith
  have xz : (xC k q:ℝ) = A*z := by simp [xC_cast,A,z,div_eq_mul_inv]
  have xl : (128:ℝ)≤(xC k q:ℝ) := by rw [xz]; nlinarith [mul_le_mul_of_nonneg_right a1 zp.le]
  have xql : 1≤xC k q := by exact_mod_cast (show (1:ℝ)≤(xC k q:ℝ) by linarith)
  have xqp : 0<xC k q := lt_of_lt_of_le zero_lt_one xql
  have lg : Real.logb 2 (xC k q:ℝ) ≤ (logC k q:ℝ) := logb_le_clog xqp
  have hd := (seven_le_logb xl).trans lg
  obtain ⟨low,high⟩ := ceiling_bracket k q qp
  have alpha : (1:ℝ)≤(alphaC k q:ℝ) := by
    nlinarith only [low, xl, hd, mul_le_mul xl hd (by norm_num : (0:ℝ)≤7) (by linarith : (0:ℝ)≤(xC k q:ℝ))]
  refine ⟨by exact_mod_cast alpha,?_,?_⟩
  · apply stYLe k _ (q:ℝ) hk ep
    · rwa [←xC_cast]
    · rw [←xC_cast]
      nlinarith only [low,mul_le_mul_of_nonneg_left lg (by linarith : (0:ℝ)≤(xC k q:ℝ))]
  · have ll : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) (by linarith)
    have qlog : (logC k q:ℝ) ≤ 3*Real.log z/Real.log 2 := by
      have hh := (clog_lt_logb_add_one xql).le
      have hx : A*z ≤ z^2 := by nlinarith [mul_le_mul_of_nonneg_right az zp.le]
      have hlog := (Real.log_le_log (mul_pos ap zp) hx).trans_eq (Real.log_pow z 2)
      rw [Real.logb,xz] at hh
      have flav := (le_div_iff₀ l2).1 (show (logC k q:ℝ) ≤ (Real.log (A*z)+Real.log 2)/Real.log 2 by
        simpa [logC,add_div,l2.ne'] using hh)
      apply (le_div_iff₀ l2).2
      push_cast at hlog
      linarith
    have extra : 1≤Real.log z*z/Real.log 2 := by
      apply (le_div_iff₀ l2).2
      have h := mul_le_mul ll (show 1≤z by linarith) (by norm_num : (0:ℝ)≤1) (by linarith : 0≤Real.log z)
      linarith
    rw [xz] at high
    have h := mul_le_mul_of_nonneg_left qlog (show 0≤A*z/16 by positivity)
    change 32*(alphaC k q:ℝ)≤(6*A+32)/Real.log 2*(Real.log z/(q:ℝ))
    calc
      _ ≤ 32*((A*z/16)*(3*Real.log z/Real.log 2))+32*(Real.log z*z/Real.log 2) := by linarith only [high,h,extra]
      _ = _ := by dsimp [z]; ring

/-- The original rational-input sparsify list, with one bound for all
nonempty subclauses and the exponent q on its number of leaves. -/
theorem canonical_eq54 (k : ℕ) (hk : 2≤k) :
    ∃ b δ : ℝ, 0<b ∧ 0<δ ∧ ∀ q:ℚ, 0<q → (q:ℝ)≤δ →
      ∀ n (φ:PFml), IsKCNF k n φ →
      let fs := sparsify k n q φ
      (fs.length:ℝ) ≤ (2:ℝ)^((q:ℝ)*n) ∧ (∀ a, ExactlyOne a φ fs) ∧
      (∀ G∈fs, IsKCNF k n G ∧ G.Nodup) ∧ ∀ G∈fs, ∀ H:Finset PLit,
      H.Nonempty → H.card≤k →
      (frequency G H:ℝ)≤ b*(Real.log (1/(q:ℝ))/(q:ℝ))^(k-H.card) := by
  obtain ⟨B,δ,bp,dp,rate⟩ := canonical_parameter k hk
  refine ⟨3*(max 1 B)^k,δ,by positivity,dp,?_⟩
  intro q hp he n φ hf
  obtain ⟨ha,y,cost⟩ := rate q hp he
  obtain ⟨sat,ok,_⟩ := stNoTaut φ
  let α := alphaC k q
  have valid := (gen (α:=α) ha (by omega : 1≤k) (ok k n hf)).2.2.1
  refine ⟨?_,?_,?_,?_⟩
  · simp only [sparsify,outputs,List.length_map]
    exact (factIIIy α k n _ ha hk (ok k n hf)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right y (Nat.cast_nonneg n)))
  · intro a
    obtain ⟨on,off⟩ := stExactlyOne (thetaC α) k (depthC α k n) (noTaut φ) a
    exact ⟨fun m=>on ((sat a).2 m), fun m=>off fun g=>m ((sat a).1 g)⟩
  · intro G hG
    exact ⟨(valid G hG).1,stNodup (thetaC α) k (depthC α k n) _ G hG⟩
  · intro G hG H hn hw
    let L := Real.log (1/(q:ℝ))/(q:ℝ)
    have non : 0≤L := by
      by_contra! hn
      have hh := mul_neg_of_pos_of_neg bp hn
      change B*(Real.log (1/(q:ℝ))/(q:ℝ))<0 at hh
      nlinarith only [hh,cost,Nat.cast_nonneg (α:=ℝ) (alphaC k q)]
    have f := subclause_bound k n α φ hk ha hf G hG H hn hw
    have pos : 0<(32*α)^(k-H.card) := pow_pos (by dsimp [α]; omega) _
    have small : frequency G H ≤ 3*(32*α)^(k-H.card) := by omega
    have coeff : B^(k-H.card) ≤ (max 1 B)^k :=
      (pow_le_pow_left₀ bp.le (le_max_right (1:ℝ) B) _).trans (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le ..))
    calc
      (frequency G H:ℝ) ≤ 3*(32*(α:ℝ))^(k-H.card) := by exact_mod_cast small
      _ ≤ 3*(B*L)^(k-H.card) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_left₀ (by positivity) cost _
      _ ≤ 3*((max 1 B)^k*L^(k-H.card)) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right coeff (pow_nonneg non _)) (by norm_num)
      _ = _ := by ring
end ExactWidth.Upper
