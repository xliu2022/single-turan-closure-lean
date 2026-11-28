# 主定理形式化：阅读与复核说明

## 从哪里开始

先读 `SingleTuran/Main.lean`。这里是论文结论的最终入口。

```lean
theorem main_theorem : MainTheoremStatement :=
  main_theorem_of_ordinary_transfer ordinary_transfer
```

最后这两行只负责连接已经证明的结果。端点种子、普通单禁图转移和中间的区间构造都在项目中有实际证明。

`SingleTuran/MainStatement.lean` 中的目标展开为：

```lean
∃ R : ℕ, ∀ r : ℕ, R ≤ r →
  SingleSpectrum.closedSingleTuranSpectrum r = familyTuranSpectrum r ∧
  familyTuranSpectrum r = ({0} : Set ℝ) ∪ Set.Icc (alpha r) 1
```

也就是

\[
\exists R\;\forall r\ge R,\qquad
\overline{\Pi_r^{(1)}}=\Pi_r^{(\infty)}
=\{0\}\cup[r!/r^r,1].
\]

同一个文件还给出三个方便直接引用的声明：

| 声明 | 对应结论 |
| --- | --- |
| `SingleTuran.closure_single_eq_family` | 论文主定理：两个谱最终相等。 |
| `SingleTuran.full_interval_corollary` | 两个谱最终都等于 `{0} ∪ [alpha r,1]`。 |
| `SingleTuran.approximation_corollary` | 任意禁图族的密度都能被一个有限非空禁图的密度逼近。 |

逼近推论中的量词是先选 `R`，再任取 `r ≥ R`、禁图族和正误差。因此阈值不依赖后面选择的目标族或误差。

## 定义与论文一致的地方

`SingleSpectrum/Turan/Basic.lean` 用有限图的真实极值边数定义普通 Turán 密度。禁止的副本是全局单射、保持边的映射；没有要求保持非边。因此这里是通常的子图禁用问题。

密度定义采用与极限等价的下确界表达，并证明极值密度序列收敛到它。证明中使用的同态避免 Lagrangian 上确界另有桥接定理，见 `SingleSpectrum/Turan/DensityBridge.lean`；它不是普通密度的替代定义。

`SingleTuran/FamilyDensity.lean` 中的禁图族是一个任意集合。它可以无限，也可以为空；每个被禁的有限图至少含一条边。空族密度为 `1`。这与草稿的约定一致。

`SingleSpectrum/Turan/Spectrum.lean` 中的 `closedSingleTuranSpectrum` 是实数上实际密度集合的拓扑闭包。有限图用 `Fin n` 编码，并有重新编号不改变密度的证明。

Lagrangian 使用论文的归一化：

\[
\lambda_r(H)=\max\left\{
r!\sum_{e\in E(H)}\prod_{v\in e}x_v:
x_v\ge0,\ \sum_vx_v=1
\right\}.
\]

`SingleTuran/InitialGap.lean` 定义 `alpha r = r! / r^r`，并证明单条边的精确 Lagrangian。

## 主证明怎样接起来

| 数学步骤 | 主要入口 |
| --- | --- |
| 有限图、同态、普通密度及密度–Lagrangian 桥接 | `SingleSpectrum/` |
| 分离、乘积上的二元标签、有限碰撞抵消 | `Separation`, `CoordinateRectangles`, `CoordinateSwitch`, `Collision` |
| 实际十元端点模板及统一碰撞界 | `EndpointTenTemplates`, `EndpointTenCollision`, `EndpointSeed` |
| 端点区间加宽、有限网格与维数传播 | `SeedWidening`, `ThetaConstruction`, `FinitePropagation`, `BCPropagation` |
| 固定初始区间及低于三分之一的区间 | `InitialInterval`, `ProfileIntervals` |
| 主导坐标、偶数计数、二项–Poisson 极限 | `Dominant*`, `ZeroTwo`, `BinomialPoisson`, `Poisson*` |
| 延伸到固定端点 `37/100` | `ProfileIntervals`, `EndpointConsequences` |
| 同一维数上的普通单禁图转移 | `OrdinaryTree*`, `OrdinaryTransfer*` |
| 转移迭代填满到 `1`，得到最终等式 | `TransferAnalysis`, `FinalTransfer`, `Main` |

`InternalProof.lean` 保留一个便于复用的条件版本，显式接收 `EndpointSeed` 和 `OrdinaryTransfer`。它的两个参数在 `Main.lean` 的最终证明中均已由项目中的无条件定理消去。

`docs/manuscript-map.md` 逐条对应草稿的 22 个带标签结论，并记录证明的重组方式。例如，完整的辅助极限命题 `τ_r → τ_*` 没有另行原样导出；主证明直接使用已经证明的最终有理阈值 `50000/150849 < 1/3`。这里完整验收的范围是主定理、两个推论及其全部所需依赖；对应表准确标明每个纸面步骤采用的形式化陈述。

## 两个原先外部输入的处理

### 端点种子

`SingleTuran.Endpoint.endpoint_seed` 证明

\[
\exists\eta>0,\qquad
[\alpha_{10},(1+\eta)\alpha_{10}]
\subseteq\operatorname{bcClosure}(10,15,3).
\]

这里的 `15` 个标签和最大度 `3` 在整个逼近过程中固定。证明使用实际有限十元图，而不是假设存在具有某个 Lagrangian 的抽象对象。

这条链包括有限毛毛虫图与连分式、辅助四元图的精确最大值、十元图的最优权重局部化、统一误差估计、共同紧集上的最大化、符号区间覆盖，以及相邻区间最终重叠。最终误差界为显式的 `q/(4000*n^5)`；大的固定常数始终通过符号化有限集合处理。

`EndpointSeedEstimates.lean` 给出实际图的局部化和误差估计，`EndpointOmegaGraphMaximum.lean` 将实际图最大值与共同紧集最大值双向连接，`EndpointSeedAssembly.lean` 完成区间拼接，`EndpointSeed.lean` 消去所有中间输入。

端点原始资料与具体对应关系保存在 `docs/external-inputs.md` 和 `paper/external/`。

### 普通单禁图转移

项目自足地证明了草稿所需的转移分支。`ordinaryTree F` 是一个明确的有限图：保留根副本 `F`；每个根顶点再带一个子副本；每个父子顶点对加一条连接边，其中另外的 `r−2` 个顶点只属于这个父子对。

精确结论是：

\[
\pi_r(\operatorname{ordinaryTree}F)
=\Upsilon_r(\pi_r(F)),\qquad
\Upsilon_r(b)=\left(\frac{r-1}{r-b}\right)^{r-1}.
\]

对应声明为 `SingleTuran.ordinaryTree_turanDensity_eq_upsilon`。实际构造和等式覆盖 `r ≥ 2`；主证明使用的接口 `SingleTuran.ordinary_transfer : OrdinaryTransfer` 按草稿需求取 `r ≥ 3`。

下界使用单个特殊顶点的 `thetaGraph` 构造。如果根副本避开这个顶点，则投影产生 `F → G`；否则，相应的子副本必须避开它，仍会产生 `F → G`。因此当 `F ↛ G` 时，整个树构造也无法映入目标。再让有限目标的 Lagrangian 趋于 `π(F)`，让完整 `(r−1)` 元图的 Lagrangian 趋于 `1`，得到所需下界。

上界先取任意有限目标的最小最优支撑。实际的权重合并证明保证该限制图保持 Lagrangian，且任意两点同属某条边。若其 Lagrangian 高于转移值，删除任意一点后的 Lagrangian 仍高于 `π(F)`。于是根副本及每个避开父顶点的子副本都能映入目标；两点覆盖性质补齐各条连接边，给出整个树构造的同态，形成矛盾。

这条证明不依赖未取得的 Ai–Ding–Liu–Yang 原始全文，也没有把其中的结论声明为公理。来源记录明确区分了草稿引用和本项目实际完成的独立证明。

## 另一处证明表达上的选择

任意禁图族谱的分类使用阈值族实现：对一个目标值 `z`，禁止所有 Lagrangian 大于 `z` 的有限图。实际普通密度的上下界证明说明，当有限 Lagrangian 能从下方逼近 `z` 时，该族的密度等于 `z`。

这一步见 `FamilyDensityRealization.lean`；它给出主定理需要的实际族谱等式，无需把一般的族谱闭性定理加入依赖。

## 如何复核

工具链由项目固定：

- Lean：`leanprover/lean4:v4.35.0-rc2`。
- mathlib：`065356127b1dc0016f66b7283ce0ce2c4055aa55`。
- 其余依赖由 `lake-manifest.json` 固定。

在具备 Elan/Lean 和依赖下载能力的环境中，解压后从项目根目录运行：

```sh
lake exe cache get
lake build
python3 scripts/verify.py --require-main --timeout 600 --jobs 1
```

最后一个命令从新的隔离目录重建证明库和 `Solution` 共 188 个模块。它检查实际 Lean 版本、已安装依赖的精确提交和证明库公开入口的覆盖范围。

证明源码检查拒绝 `sorry`、`admit`、新增 `axiom`、`native_decide`、`unsafe` 和 `implemented_by`。独立的 `Challenge.lean` 只导入 Mathlib，三个待比较定理各有一个刻意保留的证明空位。`Solution.lean` 逐一给出证明，并把陈述中的极限定义和证明库的 Turán 密度联系起来。编译后审计证明模块中所有公开及私有声明，允许的公理为

```text
propext
Classical.choice
Quot.sound
```

这是标准经典数学在 Lean 中使用的逻辑基础。项目没有新增组合学或分析学公理。

最后会实际编译：

```lean
module

import SingleTuran
import SingleTuran.MainStatement

example : SingleTuran.MainTheoremStatement :=
  SingleTuran.main_theorem

#print axioms SingleTuran.main_theorem
```

验收也比较构建前后全部 Lean 源码的 SHA-256，以排除检查期间源码变化。最终结果与逐文件哈希见 `docs/verification/final/build-report.json`；验收原始输出和全声明公理记录另有文本副本。较早目录中的局部报告只记录当时的阶段性检查，应以 `final` 报告判定完整项目。

本次干净重建中，3,868 个声明通过了公理审计。逐次运行的声明数见 `build-report.json` 的 `audited_project_declarations` 字段。
在安装 Bubblewrap 的 Linux 环境中可运行以下命令，比较三个定理并重放证明。仓库的 GitHub Actions 工作流也可以对选定的提交运行 Palomar 官方机械验证。

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config comparator.json
```

## 结论的计算范围

论文及这里的主定理都证明“存在统一的足够大阈值 `R`”。该结论不提供一个具体十进制数值的最小 `R`，也不宣称计算最优阈值。这个量词已经完整形式化；它不是留待填补的参数。

同样，逼近推论证明有限禁图的存在性。项目包含实际有限图构造，但完整证明使用经典选择与实数极限，并未把最终存在性结论另行包装成一个输入误差即可运行的搜索程序。
