#!/usr/bin/env bash
# One-time provisioning in Google Cloud Shell. Use a project you administer.
# Creates dedicated resources. If a name already exists, stop instead of adopting its trust settings.
set -euo pipefail
if [[ $# != 1 || ! $1 =~ ^[a-z][a-z0-9-]{4,28}[a-z0-9]$ ]]; then
  echo 'Usage: bash setup-chrome-publisher.sh PROJECT_ID' >&2
  exit 2
fi
project=$1
number=$(gcloud projects describe "$project" --format='value(projectNumber)')
[[ $number =~ ^[0-9]+$ ]]
name=winterlock-cws
account="$name@$project.iam.gserviceaccount.com"
pool="projects/$number/locations/global/workloadIdentityPools/$name"
condition="assertion.repository_id == '1412310519' && assertion.repository_owner_id == '366931527'"
condition+=" && assertion.environment == 'extension-stores' && assertion.ref == 'refs/heads/main'"
condition+=" && assertion.event_name == 'workflow_dispatch' && assertion.runner_environment == 'github-hosted'"
condition+=" && assertion.workflow_ref == 'winterlock-eth/winterlock/.github/workflows/extension-release.yml@refs/heads/main'"

gcloud services enable --project="$project" \
  chromewebstore.googleapis.com iam.googleapis.com iamcredentials.googleapis.com sts.googleapis.com
gcloud iam service-accounts create "$name" --project="$project" --display-name='Winterlock Chrome Web Store'
gcloud iam workload-identity-pools create "$name" --project="$project" --location=global
gcloud iam workload-identity-pools providers create-oidc github --project="$project" \
  --location=global --workload-identity-pool="$name" \
  --issuer-uri=https://token.actions.githubusercontent.com \
  --attribute-mapping='google.subject=assertion.sub,attribute.repository_id=assertion.repository_id' \
  --attribute-condition="$condition"
gcloud iam service-accounts add-iam-policy-binding "$account" --project="$project" \
  --role=roles/iam.workloadIdentityUser \
  --member="principalSet://iam.googleapis.com/$pool/attribute.repository_id/1412310519"
printf '\nCWS_SERVICE_ACCOUNT=%s\nCWS_IDENTITY_PROVIDER=%s/providers/github\n' "$account" "$pool"
