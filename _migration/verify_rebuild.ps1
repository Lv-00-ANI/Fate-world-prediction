# 抽样重建验证：删除指定模块的 olean，重建，检查成功与哈希一致
# 用法: pwsh -File _migration/verify_rebuild.ps1 -Modules "Bridge\LawRuleBridge","Classical\Analysis"
param(
  [string[]]$Modules = @(),
  [switch]$Random,
  [int]$Count = 3
)
$ErrorActionPreference = 'Stop'
$new = 'C:\Users\xingg\Desktop\命运计划\Fate-world-prediction'
$base = Join-Path $new 'FateWorld\FateV2'
$oleDir = Join-Path $new '.lake\build\lib\lean\FateWorld\FateV2'
$env:LEAN_NUM_THREADS = '1'

if ($Random) {
  $all = Get-ChildItem $base -Recurse -File -Filter *.lean | ForEach-Object {
    $_.FullName.Substring($base.Length + 1) -replace '\.lean$', ''
  }
  $Modules = $all | Get-Random -Count $Count
}

Push-Location $new
try {
  foreach ($s in $Modules) {
    $ole = Join-Path $oleDir ($s + '.olean')
    $h0 = if (Test-Path $ole) { (Get-FileHash $ole -Algorithm SHA256).Hash } else { 'NONE' }
    if (Test-Path $ole) { Remove-Item $ole -Force }
    $mod = 'FateWorld.FateV2.' + ($s -replace '\\', '.')
    $t0 = Get-Date
    $log = & lake build $mod 2>&1
    $t1 = Get-Date
    $h1 = if (Test-Path $ole) { (Get-FileHash $ole -Algorithm SHA256).Hash } else { 'NONE' }
    $ok = @($log | Select-String -SimpleMatch 'Build completed successfully').Count -gt 0
    $errs = @($log | Select-String -Pattern '^error:').Count
    $same = ($h0 -eq $h1) -and ($h0 -ne 'NONE')
    "  {0,-34} 成功={1} error={2} 耗时={3,5}s 哈希一致={4}" -f `
      $s, $ok, $errs, [math]::Round(($t1 - $t0).TotalSeconds, 0), $same
  }
} finally { Pop-Location }