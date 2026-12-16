module

public import DiamondDimerizationEntropy.BlockQuiet
@[expose] public section
namespace DiamondDimerizationEntropy.Blocks
open FlowHall Grid3 GridIce PairGraph OpenRouting SurfaceBlocks Finset Real
noncomputable section
variable {I : Type} {d m : ℕ}

/- Adapted from ice-residual-entropy/GridQuiet and GridPatch.
The error now depends on the size of a disjoint tile. The interface
uses the fractional conclusion of GridIce.splice. -/
abbrev span (d : ℕ) := d * (cube 0 d).card
def fair : Wire → ℝ := fun _ => 1/4

namespace Partition
variable [Fintype I] {M N k n : ℕ} (P : Partition M d I)
    {l r : Cell} {G : Wire → ℝ} {δ B : ℝ}

theorem flat_tiles
    (sub : pad l r m ⊆ cube 0 M) (width : Width l r m N)
    (hp : 0 < δ) (wide : 1 ≤ k*δ)
    (b : ∀ e, |(G-fair) e| ≤ 1) (hn : 0 ≤ B) (flat : P.Quiet B G) :
    Flat diamond (cube 0 M) l r m δ (96*N^2*1)
      (B+lossArea N k (span d) 1) (restrictFlow diamond (cube 0 M) (G-fair)) := by
  let q := G-fair
  have hc : 0 ≤ (1:ℝ) := zero_le_one
  intro S hs
  let A := border (tail diamond (cube 0 M)) (head diamond (cube 0 M)) S ∩
    between (tail diamond (cube 0 M)) (block (cube 0 M) l r 0) (block (cube 0 M) l r m)
  have a : (A.card:ℝ) ≤ 96*k*N^2 := by
    apply le_of_mul_le_mul_left _ hp
    calc
      _ ≤ _ := hs
      _ ≤ 96*N^2*(k*δ) := mul_le_mul_of_nonneg_left wide (by positivity)
      _ = _ := by ring
  let R := (3+4*(96*(k:ℝ)))*N^2
  have f (i : Tag) (u w : Cell) :
      |∑ x ∈ chosen (cube 0 M) l r m S ∩ box u w, if diamond x.2.2 = i.1 then q (x,i.2) else 0| ≤
        B + 6*span d*R*1 := by
    refine le_trans (P.sampled (osc diamond i q) (R := R) ?_ ?_ ?_) ?_
    · intro x
      unfold osc
      split
      · exact b _
      norm_num
    · intro x hx
      exact sub (mem_filter.mp (mem_inter.mp hx).1).1
    · intro v hv
      have r' := chosen_side diamond (cube 0 M) sub width S u w v hv
      have z : ((side (chosen (cube 0 M) l r m S ∩ box u w) v).card:ℝ) ≤
          3*N^2+4*A.card := by exact_mod_cast r'
      unfold R
      linarith only [z,a]
    have e : vol d * (6*d*R) = 6 * (span d:ℝ)*R*1 := by
      simp [vol,span]; ring
    rw [e]
    apply add_le_add_left
    by_cases u : true = i.1
    · simpa [osc,diamond,u,q,Pi.sub_apply,fair] using flat i.2
    simpa [osc,diamond,u] using hn
  have g := mask_flat diamond (cube 0 M) sub hc (q := q) (fun e _ => b e) S f
  have area := perimeter diamond (cube 0 M) sub (N := N) width
  have area' : ((((border (tail diamond (cube 0 M)) (head diamond (cube 0 M)) (block (cube 0 M) l r 0)).card:ℝ)+
      (border (tail diamond (cube 0 M)) (head diamond (cube 0 M)) (block (cube 0 M) l r m)).card)) ≤ 96*N^2 := by
    exact_mod_cast area
  intro i u w
  apply le_trans (g i u w)
  unfold R lossArea
  dsimp [A] at a
  linarith only [mul_le_mul_of_nonneg_right a hc,mul_le_mul_of_nonneg_right area' hc]

theorem patch
    (h : l.1 ≤ r.1 ∧ l.2.1 ≤ r.2.1 ∧ l.2.2 ≤ r.2.2)
    (sub : pad l r (6*(n+2)) ⊆ cube 0 M) (hk : 1944 ≤ k)
    (side : Width l r (6*(n+2)) N) (rN : N ≤ k*n)
    (g : GridIce.Feasible diamond (cube 0 M) 1 1 G)
    (cut : lossArea k k (span d) 1 ≤ rate k (1/4) * n)
    (fg : P.Quiet (rate k (1/4) * n^3) G) :
    ∃ Z, Law diamond (cube 0 M) 1 Z ∧
      (∀ e ∈ edges diamond (cube 0 M), 0 ≤ Z e ∧ Z e ≤ 1) ∧
      (∀ e : Wire, e.1 ∈ box l r → Z e = 1/4) ∧
      (∀ e : Wire, e.1 ∉ pad l r (6*(n+2)) → Z e = G e) := by
  have hp : (0:ℝ) < 1/4 := by norm_num
  have wide : 1 ≤ (k:ℝ)*(1/4) := by
    have u : (1944:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have f : GridIce.Feasible diamond (cube 0 M) 1 1 fair :=
    ⟨fun _ _ => by norm_num [fair],fun _ => by norm_num [fair]⟩
  have a : Margin diamond (cube 0 M) 1 1 (1/4) fair := ⟨f.1,fun _ => by norm_num [fair]⟩
  have p := toTargets _ _ hp zero_le_one wide f g a
  have rp := rate_pos k hp
  have nn : 0 ≤ rate k (1/4) * n^3 := by positivity
  have ff : P.Quiet (rate k (1/4) * n^3) fair := by
    intro j; simpa [fair] using nn
  have b (e) : |(G-fair) e| ≤ 1 := by
    rw [Pi.sub_apply,fair,abs_le]; constructor <;> linarith [(g.2 e).1,(g.2 e).2]
  have bf := P.flat_tiles sub side hp wide (G:=fair) (by simp) nn ff
  have bg := P.flat_tiles sub side hp wide b nn fg
  rw [restrict_sub] at bf bg
  exact splice diamond (cube 0 M) (H := fair) (F := fair) (G := G) (t := 1)
    (B := rate k (1/4)*n^3+lossArea N k (span d) 1) h sub hk side p
    (by unfold lossArea; positivity) (patch_size hp zero_le_one rN cut) bf bg

end Partition

end
end DiamondDimerizationEntropy.Blocks
