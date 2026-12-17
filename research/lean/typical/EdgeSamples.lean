import VertexSamples

/-!
# Sampling an arbitrary graph by the common neighborhood of a pair

Unlike a class-by-class estimate, this uses one incidence inequality
on edges. Neither a partition nor any bound on its size is needed.
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Filter
open scoped Classical Topology
noncomputable section
variable {n i Q : ℕ} {H : Graph n 2} {X Y : Point n} {h q a : ℝ}

theorem twice_choose (n : ℕ) : 2*(n.choose 2:ℝ) = (n:ℝ)*((n:ℝ)-1) := by
  cases n with
  | zero => norm_num
  | succ m =>
    have h := Nat.descFactorial_eq_factorial_mul_choose (m+1) 2
    norm_num [Nat.descFactorial_succ] at h
    have hc := congrArg (fun x : ℕ => (x:ℝ)) h
    push_cast at hc ⊢
    linarith

theorem edge_around {m : ℕ} {x : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (hx : 0 ≤ x) (hhx : 1 ≤ h*x) (hm : Around h x m) :
    Around (4*h) (x^2/2) (m.choose 2) := by
  obtain ⟨hl,hu⟩ := hm
  have hl' : (1-2*h)*x ≤ (m:ℝ)-1 := by linarith
  have hp : 0 ≤ (1-2*h)*x := mul_nonneg (by linarith) hx
  have hv := mul_le_mul hl hl' hp (Nat.cast_nonneg _)
  have hw := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
  have hc := mul_le_mul_of_nonneg_right (show h^2 ≤ h by nlinarith) (sq_nonneg x)
  constructor
  · linarith only [hv,twice_choose m,sq_nonneg (h*x),mul_nonneg hh (sq_nonneg x)]
  · linarith only [hw,twice_choose m,hc,Nat.cast_nonneg (α:=ℝ) m,mul_nonneg hh (sq_nonneg x)]

def pairRow (H : Graph n 2) (X : Point n) := edges n 2 (nexts H X)

theorem Common.edges_fit (hH : Common Q h H) (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (hi : i ≤ Q) (hn : 1 ≤ h*(ratio i*n)) (hx : X.card = i) :
    Around (4*h) (ratio i^2*((n:ℝ)^2/2)) (pairRow H X).card := by
  have he := hH X (hx.le.trans hi)
  rw [hx] at he
  rw [pairRow,edges_card,← mul_div_assoc,← mul_pow]
  exact edge_around hh hh' (mul_nonneg (ratio_pos i).le (Nat.cast_nonneg _)) hn he

theorem Common.on_edges (hH : Common 4 h H) (hh : 0 ≤ h) (hh' : h ≤ 1/4)
    (h₂ : 1 ≤ h*(ratio 2*n)) (h₄ : 1 ≤ h*(ratio 4*n)) :
    RowsOn 2 univ (pairRow H) (ratio 2^2) ((n:ℝ)^2/2) (4*h) := by
  intro C hC hd
  refine ⟨fun _ _ => subset_univ _,?_,?_,?_⟩
  · rw [card_univ,edge_count]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 1+4*h))
    linarith [twice_choose n,Nat.cast_nonneg (α:=ℝ) n]
  · exact fun X hx => hH.edges_fit hh hh' (by decide) h₂ (mem_sets.mp (hC hx))
  intro X hx Y hy hne
  have hxy := card_union_of_disjoint (hd X hx Y hy hne)
  rw [mem_sets.mp (hC hx),mem_sets.mp (hC hy)] at hxy
  have hu := (hH.edges_fit hh hh' (by decide) h₄ hxy).2
  rw [pairRow,nexts_union,edge_inter,show ratio 4 = ratio 2^2 from ratio_double 2] at hu
  exact hu

def Smooth (a : ℝ) (H : Graph n 2) : Prop :=
  ∀ R : Graph n 2, ∃ B : Point n, B.card ≤ exceptions 2 (ratio 2^2) (a/2) ∧
    ∀ X ∈ sets n 2, Disjoint X B →
      ((R ∩ pairRow H X).card:ℝ) ≤ ((R.card:ℝ)+a*n.choose 2)/16

theorem smooth_whp (ha : 0 < a) : WHP 2 (fun _ H => Smooth a H) := by
  obtain ⟨h,hh,hu⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1/4)
    (show 0 < (a/2)^2/64 by positivity))
  obtain ⟨hl,ht⟩ := lt_min_iff.mp hu
  have hp (i : ℕ) := ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
    (ratio_pos i)).const_mul_atTop hh
  apply (common_whp 4 hh).mono
  filter_upwards [(hp 2).eventually_ge_atTop 1,(hp 4).eventually_ge_atTop 1,
    eventually_ge_atTop 2] with n h₂ h₄ hn H hH R
  have he := hH.on_edges hh.le hl.le h₂ h₄
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < (n:ℝ) := by linarith
  obtain ⟨B,hB,h'⟩ := he.upper (by decide) (by positivity) (by linarith)
    (pow_pos (ratio_pos _) _) (by positivity) (show 0 < a/2 by positivity)
    (by linarith) (subset_univ R)
  refine ⟨B,hB,?_⟩
  intro X hx hd
  apply (h' X hx hd).trans
  have hv : (n:ℝ)^2/2 ≤ 2*n.choose 2 := by nlinarith [twice_choose n]
  rw [show ratio 2^2 = 1/16 by norm_num [ratio]]
  linarith [mul_le_mul_of_nonneg_left hv ha.le]

end
end Typical.Links
