import Extensions
import Chernoff

/-!
# A common binomial experiment for single and double neighbourhoods
-/
namespace Typical.Extensions
open Finset Blocks Induced Trials
open scoped Classical
noncomputable section
variable {n k i b Q : ℕ} {X Y : Point n} {H : Graph n k} {v w : Fin n}

structure Shape (i b : ℕ) (X Y : Point n) : Prop where
  left : X.card = b
  right : Y.card = b
  overlap : (X ∩ Y).card = i
  gap : b ≤ i+1

theorem Shape.le (h : Shape i b X Y) : i ≤ b := by
  rw [← h.overlap,← h.left]
  exact card_le_card inter_subset_left

theorem Shape.self (X : Point n) : Shape X.card X.card X X :=
  ⟨rfl,rfl,by simp,by omega⟩

theorem Shape.neighbors (hv : v ∉ X) (hw : w ∉ X) (hne : v ≠ w) :
    Shape X.card (X.card+1) (insert v X) (insert w X) := by
  refine ⟨card_insert_of_notMem hv,card_insert_of_notMem hw,?_,le_rfl⟩
  rw [insert_inter_of_notMem (by simp [hne,hv]),inter_insert_of_notMem hw,inter_self]

theorem Shape.advance (h : Shape i b X Y) (hv : v ∈ both H X Y) :
    Shape (i+1) (b+1) (insert v X) (insert v Y) := by
  have hx := (mem_nexts.mp (mem_both.mp hv).1).1
  have hy := (mem_nexts.mp (mem_both.mp hv).2).1
  refine ⟨by rw [card_insert_of_notMem hx,h.left],by rw [card_insert_of_notMem hy,h.right],
    ?_,Nat.succ_le_succ h.gap⟩
  rw [← insert_inter_distrib,card_insert_of_notMem (by simp [hx]),h.overlap]

def cost (k i b : ℕ) := 2*b.choose (k-1) - i.choose (k-1)
def mean (n k i b : ℕ) := (n:ℝ)/2^(cost k i b)
def request (k : ℕ) (X Y : Point n) (v : Fin n) := fresh k X {v} ∪ fresh k Y {v}

theorem mem_one {e : Edge n k} (hv : v ∉ X) :
    e ∈ fresh k X {v} ↔ v ∈ e.val ∧ e.val ⊆ insert v X := by
  rw [mem_fresh,union_singleton]
  constructor
  · rintro ⟨he,h⟩
    refine ⟨by_contra fun hh => h ?_,he⟩
    intro u hu
    exact (mem_insert.mp (he hu)).resolve_left (by rintro rfl; exact hh hu)
  · rintro ⟨he,h⟩
    exact ⟨h,fun hs => hv (hs he)⟩

theorem card_one (hk : 0 < k) (hv : v ∉ X) :
    (fresh k X {v}).card = X.card.choose (k-1) := by
  rw [fresh_card _ (by simpa using hv),card_singleton,Nat.choose_succ_left _ _ hk]
  omega

theorem req_cost (hk : 0 < k) (h : Shape i b X Y) (hv : v ∈ (X ∪ Y)ᶜ) :
    (request k X Y v).card = cost k i b := by
  obtain ⟨hx,hy⟩ : v ∉ X ∧ v ∉ Y := by simpa using hv
  have hz : v ∉ X ∩ Y := by simp [hx]
  have hi : fresh k X {v} ∩ fresh k Y {v} = fresh k (X ∩ Y) {v} := by
    ext e
    rw [mem_inter,mem_one hx,mem_one hy,mem_one hz,insert_inter_distrib,subset_inter_iff]
    exact ⟨fun hh => ⟨hh.1.1,hh.1.2,hh.2.2⟩,fun hh => ⟨⟨hh.1,hh.2.1⟩,hh.1,hh.2.2⟩⟩
  have he := card_union_add_card_inter (fresh k X {v}) (fresh k Y {v})
  rw [hi,card_one hk hx,card_one hk hy,card_one hk hz,h.left,h.right,h.overlap] at he
  unfold request cost
  omega

theorem req_mem {e : Edge n k} (hv : v ∈ (X ∪ Y)ᶜ) (he : e ∈ request k X Y v) :
    v ∈ e.val ∧ e.val ⊆ insert v (X ∪ Y) := by
  obtain ⟨hx,hy⟩ : v ∉ X ∧ v ∉ Y := by simpa using hv
  rcases mem_union.mp he with he | he
  · obtain ⟨hh,hs⟩ := (mem_one hx).mp he
    exact ⟨hh,hs.trans (insert_subset_insert v subset_union_left)⟩
  · obtain ⟨hh,hs⟩ := (mem_one hy).mp he
    exact ⟨hh,hs.trans (insert_subset_insert v subset_union_right)⟩

theorem req_disjoint (k : ℕ) (X Y : Point n) :
    (↑(X ∪ Y)ᶜ : Set (Fin n)).PairwiseDisjoint (request k X Y) := by
  intro v hv w hw hne
  apply disjoint_left.mpr
  intro e he hg
  have hh := (req_mem hw hg).2 (req_mem hv he).1
  exact mem_compl.mp hv ((mem_insert.mp hh).resolve_left hne)

theorem req_success (H : Graph n k) (X Y : Point n) :
    Trials.successes (X ∪ Y)ᶜ (request k X Y) H = both H X Y := by
  ext v
  simp only [Trials.successes,mem_filter,mem_compl,mem_union,not_or,request,
    union_subset_iff,mem_both,mem_nexts]
  exact and_and_and_comm

theorem mean_pos (hn : 0 < n) (k i b : ℕ) : 0 < mean n k i b := by
  unfold mean
  positivity

theorem cost_bound (hk : 2 ≤ k) (hb : b ≤ i+1) :
    cost k i b ≤ (b+1).choose (k-1) := by
  unfold cost
  by_cases hi : b ≤ i
  · have := Nat.choose_le_choose (k-1) hi
    have := Nat.choose_le_choose (k-1) (show b ≤ b+1 by omega)
    omega
  have hbi : b = i+1 := by omega
  have ht := Nat.choose_le_choose (k-1-1) (show i ≤ i+1 by omega)
  rw [Nat.choose_succ_left _ _ (by omega : 0 < k-1),hbi,
    Nat.choose_succ_left i _ (by omega : 0 < k-1)]
  omega

theorem cost_self (k i : ℕ) : cost k i i = i.choose (k-1) := by
  unfold cost
  omega

theorem mean_self (n k i : ℕ) : mean n k i i = loss n k i := by
  rw [mean, cost_self,loss]

theorem joint_mean (hn : 0 < n) {i b : ℕ} (hk : i ≤ b) (k : ℕ) :
    mean n k i b = (loss n k b)^2 / loss n k i := by
  have hc : cost k i b + i.choose (k-1) = b.choose (k-1)*2 := by
    unfold cost
    have h := Nat.choose_le_choose (k-1) hk
    omega
  have he : (2:ℝ)^(cost k i b) * 2^(i.choose (k-1)) = (2^(b.choose (k-1)))^2 := by
    rw [← pow_add,hc,pow_mul]
  unfold mean loss
  field_simp
  linear_combination (norm:=ring) -he

theorem mean_lower (hk : 2 ≤ k) (hb : b ≤ i+1) (hq : b ≤ Q) :
    loss n k (Q+1) ≤ mean n k i b := by
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by norm_num) ((cost_bound hk hb).trans
      (Nat.choose_le_choose _ (Nat.add_le_add_right hq _))))

def Fits (h : ℝ) (X Y : Point n) (H : Graph n k) : Prop :=
  Around h (mean n k (X ∩ Y).card X.card) (both H X Y).card

theorem one_row (hk : 2 ≤ k) (hs : Shape i b X Y) (hq : b ≤ Q)
    {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hQ : 4*(Q:ℝ) ≤ h*n) :
    prob (Signal.fails (Fits h X Y : Graph n k → Prop)) ≤
      2 * Real.exp (-(h^2 * loss n k (Q+1))/16) := by
  have hc (v) (hv : v ∈ (X ∪ Y)ᶜ) := req_cost (by omega : 0 < k) hs hv
  have ha : ((X ∪ Y).card:ℝ) ≤ 2 * Q := by
    have he := card_union_le X Y
    rw [hs.left,hs.right] at he
    exact_mod_cast (show (X ∪ Y).card ≤ 2*Q by omega)
  have he : ((X ∪ Y)ᶜ.card:ℝ) = n - ((X ∪ Y).card:ℝ) := by
    rw [card_compl,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ (X ∪ Y))]
  have hl : (1-h/2)*mean n k i b ≤ ((X ∪ Y)ᶜ.card:ℝ)/2^(cost k i b) := by
    rw [he,mean,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hr : ((X ∪ Y)ᶜ.card:ℝ)/2^(cost k i b) ≤ mean n k i b := by
    rw [he,mean]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
  have he' := concentration hc (req_disjoint k X Y) hh hh'
    (by unfold mean; positivity) hl hr
  apply le_trans (Signal.prob_mono ?_) (le_trans he' ?_)
  · intro H hH
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have hz : ¬ Fits h X Y H := (mem_filter.mp hH).2
    unfold Fits at hz
    rw [hs.overlap,hs.left] at hz
    rw [req_success]
    exact hz
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (mean_lower (n:=n) hk hs.gap hq) (sq_nonneg h)]

end
end Typical.Extensions
