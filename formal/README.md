# 四模式反例的 Lean 4 核验

范围为 [中文短证第 1 页](../answer.pdf) 与 [英文短证](../short.pdf) 的结论。三维两场反例、四模式的偶数精确阈值、一般次数族与旧稿的结论均未在此形式化。核对结果见 [完整构建记录](../verification/lean.txt) 和 [脱离 Mathlib 的导出重放记录](../verification/replay.txt)。

## 要核对的命题

[SwitchFlows.lean](SwitchFlows.lean) 将状态定义为 `ℝ × ℝ × ℝ`，模式为 `Bool × Bool`，场为 $(\pm1,\pm1,12x^2-80y^4)$。`Arc` 要求轨迹在闭段上连续、开段内满足原微分方程。`arc_iff` 证明这与显式多项式流一致，包括唯一性方向。`Chain` 连接各段。`reach T N` 只接受非空词，每段严格正时长，长度至多 $N+1$，总时长严格小于 $T$。邻域按实数乘积的通常拓扑取内部。

[SwitchLower.lean](SwitchLower.lean) 用分段五次多项式估计 $y$ 的贡献，再对 $x$ 的三次代价用支撑直线，得到任意 $u\ge0$ 的估计
\[
 3u^2\tau-2Nu^3\le z+\tau^5.
\]
取 $u=\tau^2$ 即知 $NT\le1$ 且 $\tau<T$ 时不可能有 $z<0$ 的竖轴终点。该证法也处理 $N=0$。

[SwitchUpper.lean](SwitchUpper.lean) 以 $n=2m+3$ 编码全部奇预算。给定小目标 $(x,y,z)$ 后，前两段时长分别修正 $(x+y)/2$ 与 $(y-x)/2$，精确得到水平终点。随后在一对高度严格夹住 $z$ 的缩放参数间使用介值定理，得到开邻域内每一点的实际正时间词。

[Switching.lean](Switching.lean) 汇总五项关键结果。名称均在命名空间 `Switching` 中。

| 名称 | 结论 |
|---|---|
| `counterexample` | 4 个模式，每个场处处实解析，STLC 且不存在统一切换上限 |
| `negative_requires_many` | 到达任意 $z<0$ 的 $(0,0,z)$ 必须 $1<NT$ |
| `matching` | $0<T\le1$ 时必要条件 $N>1/T$，且有 $N\le1/T+2$ 达成内点 |
| `odd_exact` | 奇数 $N\ge3$ 时，内点条件等价于 $1<NT$ |
| `arc_iff` | 每个正时间段原微分方程的解与显式流等价 |

## 只重放导出的声明

从项目根目录运行。使用 Lean 4.36.0 的 `leanchecker`、`nanoda_bin`、`zstd` 和 Bash。脚本清除 `LEAN_PATH`，校验导出文件的 SHA-256，流式解压并分别交给 Lean 内核与 Nanoda。此步骤不需要下载 Mathlib。

```sh
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
bash formal/replay.sh
```

若只有 Lean 检查器，可单独运行内核重放。

```sh
ulimit -s 65536
export LEAN_NUM_THREADS=1
zstd -dc verification/proof.ndjson.zst | leanchecker --from-export /dev/stdin
```

压缩文件为 [proof.ndjson.zst](../verification/proof.ndjson.zst)。解压后有 119,688,633 字节。SHA-256 为 `84cf51b4d4bfdab66c157402ed4764092d3dd01b58ae5be0f47f4233c3372d6a`。导出格式为 3.1.0。`nanoda.json` 限制许可公理为 `propext`、`Classical.choice`、`Quot.sound`，遇到其他公理即报错。核验通过的 22,985 项声明包括依赖。重放日志中下划线是打印器省略的证明项，实际导出包含证明。

## 从四个源文件重建

`lean-toolchain` 固定 Lean 4.36.0，`lakefile.toml` 固定 [Mathlib 提交 fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。可以在有这些依赖的环境下于本目录使用 `lake build`。核验记录采用下列离线路径，参数指向已编译的 `.lake/packages` 目录，其内部应有 `mathlib/.lake/build/lib/lean` 等。此脚本只把构建产物写入本项目 `formal/.build`。

```sh
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
sh formal/check.sh "$HOME/Documents/Research/low-dimensional-stlc-3d-lean-1220/.lake/packages"
```

其他机器可将参数换为本地同版本依赖目录，或省去参数以使用 `formal/.lake/packages`。还需 `leanexport` 和上述两个核验器。脚本按依赖顺序重新检查四份源文件并生成内核项，启用警告即失败，逐模块内核重放，导出五个定理的依赖闭包并与压缩档案逐字节核对，再分别运行两个核验器。逐字节一致是本项目版本复现检查，跨版本时即使定理相同也可能有差异。

本机使用的检查器二进制摘要列在 [工具记录](../verification/tools.txt)。没有把本机的编译器、其他项目文件或整个 Mathlib 仓库复制到包内。
