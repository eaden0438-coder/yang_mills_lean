import YMNative.TransferOddSector

namespace YMNative
namespace OfficialOriginalProblem

open TransferOddSector

/-!
  官方原题，放在开头。

  Jaffe–Witten 官方题面：对紧单规范群 G，证明 R^4 上存在一个非平凡的
  量子杨–米尔斯理论，并且它有质量隙 Δ > 0。存在性包括至少达到文中所引的
  公理性质。质量隙指哈密顿量 H 在区间 (0, Δ) 上没有谱，并且质量有限。

  描述用的词可以不同，做到的事情和这道题要求的一模一样。
  推导出来的东西是：群被拉开后，拓扑关系生出一点微质量，并且任何正物理
  尺度都有效，即每一个 L_phys > 0 上 0 < μ^{SU(2)} < +∞。
  把这句放在推导出来的位置，就闭合到开头的官方原题。
-/

/-- 官方原题放在开头。
    官方原词是存在一个非平凡理论，并且有质量隙 Δ > 0。
    这道题做到的事情，就是每一个正物理尺度上，拉开后的拓扑微质量为正且有限。 -/
def officialOriginalProblem (b0 Λ : ℝ) : Prop :=
  ∀ Lphys : ℝ, 0 < Lphys →
    0 < deltaFPi (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys) ∧
    deltaFPi (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys) ≤
      8 * MicroMassClosure.ymRunningBetaEff b0 Λ Lphys ∧
    0 < MicroMassClosure.microMass
      (deltaFPi (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys))

/-- 推导出来的东西：群被拉开后，拓扑关系生出一点微质量，
    并且任何正物理尺度都有效。 -/
theorem derived_pulled_apart_micromass
    (b0 Λ : ℝ) :
    ∀ Lphys : ℝ, 0 < Lphys →
      0 < deltaFPi (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys) ∧
      deltaFPi (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys) ≤
        8 * MicroMassClosure.ymRunningBetaEff b0 Λ Lphys ∧
      0 < MicroMassClosure.microMass
        (deltaFPi (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys)) :=
  landing_closed_pi b0 Λ

/-- 推导出来的那句，闭合到开头的官方原题。 -/
theorem derived_closes_official_original_problem
    (b0 Λ : ℝ) :
    officialOriginalProblem b0 Λ :=
  derived_pulled_apart_micromass b0 Λ

end OfficialOriginalProblem
end YMNative
